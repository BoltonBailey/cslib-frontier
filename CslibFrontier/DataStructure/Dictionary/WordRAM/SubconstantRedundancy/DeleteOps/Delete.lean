/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PathCheck.InsertWalk
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Delete
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Init
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.LoopGeom
import CslibFrontier.Tactic.ValidProg.Cost

/-!
# Unified Path-Recording and Deletion Programs (`DeleteOps.Delete`)

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.3, Algorithm 3 `DeleteAndGetQuotient`). Composes `Ops.RouteZero`, `Ops.StepCoord`,
`Ops.NodeEnv`, `Ops.NodeQuery`, `InnerStorageWait`, `RootStorage.Delete`, `UpdateOps.Frame`,
`DeleteOps.NodeOps`, and `PathCheck.InsertWalk` into three deterministic Word-RAM programs
(`0` `rand` calls):

1. **Path recording (`recordKeyPathGenProg`)**: routes `(tag, idx)` (real key `idx < U` for
   `tag = 0`, sentinel `U + idx` with `idx < n` for `tag = 1`) across levels `1 .. depth`, staging
   `(nodeAt j z, idAt j z)` into `workPathBitOff` fields `0` and `1` via
   `PathCheck.insWritePathPairGenProg` to establish `PathCheck.InsPathOk`, and returning
   `((nodeAt 1 z).val, (idAt depth z).val)` in at most `P.depth * (maxEdgeCost P + 104)` memory
   calls (`96 + 8 = 104` fixed calls per level) under strict `Fits w U` (no `V` bound).
2. **Generalized Algorithm 3 (`deleteFromGenProg`)**: for any `1 ≤ m₀ ≤ P.depth` with pre-staged
   field-`0` path nodes `nodeAt j x` (`1 ≤ j ≤ m₀`), runs the iterative two-pass realization of
   `TreeSchedule.TreeState.deleteAndGetQuotient` at level `m₀`: `m₀ - 1` downward steps (`166`
   calls each: `2` node read, `144` waiting-list env build, `6` lookup, at most `2` head peek, `12`
   to write `(zId, mode, prevId)` into fields `1 .. 3`), one level-`1` `rootDeleteGenProg` call
   (`36 * P.rootSlabSize + 852` worst-case, `1044` amortized against `rootForestPot`), and
   `m₀ - 1` upward steps (`maxEdgeCost P + 440` calls each: `10` for five stack reads, `96` plus
   one forward edge step, and at most `54 + 280 = 334` for `nodeQuerySubGenProg` and inner
   `nodeReplaceSubGenProg`, or `162` for `nodeRemoveWaitSubGenProg`), plus `112 * leafRounds + 108`
   (`388 - 280 = 108`) once when `m₀ = P.depth` (`0` leaf rounds when `m₀ < P.depth`). The
   combined per-level fixed cost is `606 = 166 + 440`, captured by `deleteFromCost`.
3. **Normal-path deletion (`deleteNormalMemGenProg`)**: composes `recordKeyPathGenProg` with
   `deleteFromGenProg` at `m₀ = P.depth`, refining `TreeSchedule.TreeState.normalDeleteMem` under
   strict `Fits w U` and `V < 2 ^ w`, confining writes to the trinomial scratch buffer and the
   canonical bitstream (excluding the `clmul` lookup table).

## Main definitions

* `DeleteOps.RecordKeyPathArgs`, `DeleteOps.encRecordKeyPathArgs`: `48`-word argument record
  `(sub, univ, branchBits0, tag, idx)` and its faithful register encoding.
* `DeleteOps.recordKeyPathGenProg`, `DeleteOps.RecordKeyPathPre`: non-exposed path-recording
  program and its non-exposed safety domain.
* `DeleteOps.DeleteFromArgs`, `DeleteOps.encDeleteFromArgs`: `66`-word argument record
  `(env, mmRep, level, rootNode, keyId)` and its faithful register encoding.
* `DeleteOps.deleteFromCost`: memory-cost bound for `deleteFromGenProg`, parameterized by `m₀`,
  level-`1` root-deletion cost, and leaf relocation round count.
* `DeleteOps.deleteFromGenProg`, `DeleteOps.DeleteFromPre`, `DeleteOps.DeleteFromPost`:
  non-exposed generalized Algorithm 3 program, its non-exposed safety domain, and its canonical
  postcondition (returned `(quot, val)`, frontier, well-formedness, `TreeMemRep`, amortized cost,
  and `workPathOff` slot preservation).
* `DeleteOps.DeleteNormalArgs`, `DeleteOps.encDeleteNormalArgs`: `67`-word argument record
  `(env, mmRep, tag, idx)` and its faithful register encoding.
* `DeleteOps.deleteNormalMemGenProg`, `DeleteOps.DeleteNormalMemPre`: non-exposed normal-path
  deletion program and its non-exposed safety domain.

## Main results

* `DeleteOps.realizes_recordKeyPathGen`, `DeleteOps.realizes_deleteFromGen`,
  `DeleteOps.realizes_deleteNormalMemGen`: uniform parameter-free `Realizes .exact` (`work = 0`)
  certificates for the three exported programs.
* `DeleteOps.recordKeyPath_spec`: canonical `RecordKeyPathPre` and `Memory.FramedTriple`
  specification establishing `PathCheck.InsPathOk` through `P.depth`.
* `DeleteOps.deleteFrom_spec`: canonical `DeleteFromPre` and `Memory.FramedTriple` specification
  refining `TreeSchedule.TreeState.deleteAndGetQuotient` for any `1 ≤ m₀ ≤ P.depth`.
* `DeleteOps.deleteNormalMem_spec`: canonical `DeleteNormalMemPre` and `Memory.FramedTriple`
  specification refining `TreeSchedule.TreeState.normalDeleteMem`.

## Implementation notes

* **Explicit `mmRep` field**: `Ops.NodeSubEnv` (`33` words) omits `MinimapReplaceLayout`
  (`5` words), needed by `DeleteOps.NodeReplaceSubArgs` at leaves, so `DeleteFromArgs` and
  `DeleteNormalArgs` carry `mmRep` directly. `RecordKeyPathArgs` drops the unused `14`-word
  `RootForestEnv` from `Ops.QueryEnv`.
* **Field-`0`-only precondition and stack frame**: `deleteFrom_spec` requires only field `0`
  (`nodeAt j x` for `1 ≤ j ≤ m₀`) rather than `InsPathOk`, and `DeleteFromPost.workPath_frame`
  preserves every field `0` plus all four fields at `j < 2` and `m₀ < j ≤ P.depth`, supporting
  truncated prefix deletion (`SubtreeHarvest/DeletePrefix`) at `m₀ = ℓ₀ - 1` when a popped
  waiting-list key shares `z`'s ancestor nodes while field `1` holds `z`'s IDs at `ℓ₀ .. P.depth`.
* **Non-vacuity witness**: a `private example` (reusing `Ops.exists_validRegime_three_le_depth`)
  verifies unconditionally all three `realizes_*` certificates, `3 ≤ P.depth`, `Fits w U`,
  `V < 2 ^ w`, zero leaf-round dependence of `deleteFromCost` at `m₀ = 2 < P.depth`, and
  `DeleteFromPre` plus a `Memory.FramedTriple` (with amortized cost) at `m₀ = 1` returning
  `(0, 0)` on an empty root forest initialized via `rootInitAllGenProg_framedTriple` (no
  `TreeMemRep`). The `recordKeyPath_spec`, `deleteFrom_spec` (`m₀ = 2`), and
  `deleteNormalMem_spec` (`tag = 0` and `tag = 1`) instantiations are conditional on `TreeMemRep`
  (plus frontier, `Memory.WellFormed`, `WellFormedPadded`, membership, and load/node or
  `AllGoodSeeds` premises), because coordinate routing requires `ClmulTabRep`,
  `TrinomialParamsValid`, and encoded `LevelDesc` rows.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DeleteOps

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.SubconstantRedundancy.TreeSchedule.TreeState
  (deleteQuot deleteVal DeletePrefixPost deleteAndGetQuotient_spec)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageWait
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PathCheck
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.UpdateOps

/-! ## Section 1: Arguments, Cost Bound, Programs, and Realizability -/

private theorem workPathFieldPre_with_mem {w : ℕ} {a : WorkPathFieldArgs} {s : Memory.State}
    (hp : WorkPathFieldPre w a s) (mem' : ℕ → ℕ) :
    WorkPathFieldPre w a { mem := mem', frontier := s.frontier } :=
  ⟨hp.three_le_w, hp.fieldBits_pos, hp.level_le_depth, hp.field_lt_four, hp.fit_off, hp.access⟩

/-- `48`-word argument record `(sub, univ, branchBits0, tag, idx)` for `recordKeyPathGenProg`. -/
structure RecordKeyPathArgs where
  /-- Sub-root query and routing environment (`44` words). -/
  sub : SubQueryEnv
  /-- External key universe `U`. -/
  univ : ℕ
  /-- Top-level branching bit width `P.branchBits 0`. -/
  branchBits0 : ℕ
  /-- Key-kind tag (`0` for a real key `idx < U`, `1` for a sentinel key `U + idx`). -/
  tag : ℕ
  /-- Key index within the real universe (`< U`) or sentinel range (`< n`). -/
  idx : ℕ
  deriving DecidableEq

/-- Faithful `48`-word register encoding of `RecordKeyPathArgs`. -/
word_enc_structure encRecordKeyPathArgs : RecordKeyPathArgs where
  sub : encSubQueryEnv, univ : wordWords, branchBits0 : wordWords,
  tag : wordWords, idx : wordWords
instance : WordEncoding RecordKeyPathArgs := ⟨48, encRecordKeyPathArgs⟩

private structure RecordPathState where
  level : ℕ
  coord : LevelCoordWord
  deriving DecidableEq
private word_enc_structure encRecordPathState : RecordPathState where
  level : wordWords, coord : encLevelCoordWord
private instance : WordEncoding RecordPathState := ⟨4, encRecordPathState⟩

private def recordKeyPathStepGenProg : SubQueryEnv × RecordPathState → Memory.Prog RecordPathState
  | (env, st) => do
    let cNext ← stepGlobalCoordFwdGenProg ⟨env.descEnv, st.level, st.coord⟩
    insWritePathPairGenProg ⟨env.ns, st.level + 1, cNext.node, cNext.id⟩
    pure ⟨st.level + 1, cNext⟩

private def RecordKeyPathStepPre (w : ℕ) :
    SubQueryEnv × RecordPathState → Memory.State → Prop
  | (env, st), s =>
    let ps := stepGlobalCoordFwdGenProg ⟨env.descEnv, st.level, st.coord⟩
    let cNext := (Memory.spec 0).clientResult s ps
    StepGlobalCoordFwdPre w ⟨env.descEnv, st.level, st.coord⟩ s ∧
    InsWritePathPairPre w ⟨env.ns, st.level + 1, cNext.node, cNext.id⟩
      ((Memory.spec 0).clientState s ps)

private theorem realizes_recordKeyPathStepGen :
    Realizes .exact recordKeyPathStepGenProg WordEncoding.encode WordEncoding.encode
      RecordKeyPathStepPre (fun _ _ => 0) := by
  realize [realizes_stepGlobalCoordFwdGen, realizes_insWritePathPairGen]
  all_goals
    rcases d with ⟨env, st⟩
    obtain ⟨hsp, hwp⟩ := h
    have ⟨⟨⟨_, _, hfb_pos, _, _, hfit_off, _⟩, _, _⟩, _⟩ := hsp
    have hfit : st.level + 1 < 2 ^ w :=
      ((Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide : 0 < 24) hfb_pos)).trans
        (Nat.le_add_left _ _)).trans_lt hfit_off
    first
    | exact hsp | exact hwp
    | (change _ < 2 ^ w
       omega)

private def recordKeyPathLoopGenProg :
    (SubQueryEnv × RecordPathState) × ℕ → Memory.Prog RecordPathState :=
  fun ((env, st₀), fuel) => iterate recordKeyPathStepGenProg env fuel st₀

private theorem realizes_recordKeyPathLoopGen :
    Realizes .exact recordKeyPathLoopGenProg WordEncoding.encode WordEncoding.encode
      (fun w ((env, st₀), fuel) s =>
        iterationSafe recordKeyPathStepGenProg RecordKeyPathStepPre w env fuel st₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ (WordEncoding.encode (α := SubQueryEnv))
    (WordEncoding.encode (α := RecordPathState)) realizes_recordKeyPathStepGen
    fun ⟨env, st⟩ s => by
      have := memoryCost_stepGlobalCoordFwd_pos ⟨env.descEnv, st.level, st.coord⟩ s
      dsimp only [recordKeyPathStepGenProg]
      prog_cost

/-- Route `(a.tag, a.idx)` across levels `1 .. depth`, staging `(nodeAt j z, idAt j z)` into
`workPathBitOff` fields `0` and `1` and returning `(node_1, id_depth)` (`0` `rand` calls). -/
def recordKeyPathGenProg (a : RecordKeyPathArgs) : Memory.Prog (ℕ × ℕ) := do
  let c1 ← routeKeyToCoordOneGenProg (⟨a.univ, a.branchBits0, a.sub.descEnv⟩, (a.tag, a.idx))
  insWritePathPairGenProg ⟨a.sub.ns, 1, c1.node, c1.id⟩
  let rf ← recordKeyPathLoopGenProg ((a.sub, ⟨1, c1⟩), a.sub.ns.ls.depth - 1)
  pure (c1.node, rf.coord.id)

/-- Non-exposed safety domain for `recordKeyPathGenProg`: positive depth, top-level `0 → 1`
routing, level-`1` path-pair staging, and iteration safety for the `depth - 1` forward steps. -/
def RecordKeyPathPre (w : ℕ) (a : RecordKeyPathArgs) (s : Memory.State) : Prop :=
  let pr := routeKeyToCoordOneGenProg (⟨a.univ, a.branchBits0, a.sub.descEnv⟩, (a.tag, a.idx))
  let c1 := (Memory.spec 0).clientResult s pr
  let s₁ := (Memory.spec 0).clientState s pr
  1 ≤ a.sub.ns.ls.depth ∧
  RouteKeyToCoordOnePre w (⟨a.univ, a.branchBits0, a.sub.descEnv⟩, (a.tag, a.idx)) s ∧
  InsWritePathPairPre w ⟨a.sub.ns, 1, c1.node, c1.id⟩ s₁ ∧
  iterationSafe recordKeyPathStepGenProg RecordKeyPathStepPre w a.sub (a.sub.ns.ls.depth - 1)
    ⟨1, c1⟩ ((Memory.spec 0).clientState s₁
      (insWritePathPairGenProg ⟨a.sub.ns, 1, c1.node, c1.id⟩))

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for
`recordKeyPathGenProg`. -/
theorem realizes_recordKeyPathGen :
    Realizes .exact recordKeyPathGenProg WordEncoding.encode WordEncoding.encode
      RecordKeyPathPre (fun _ _ => 0) := by
  realize [realizes_routeKeyToCoordOneGen, realizes_insWritePathPairGen,
    realizes_recordKeyPathLoopGen]
  all_goals
    obtain ⟨hd1, hr, hw, hl⟩ := h
    have ⟨_, ⟨_, _, hw1, _⟩, _⟩ := hr
    have h1w : 1 < 2 ^ w :=
      Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos hw1)
    first
    | exact hr | exact hw | exact hl | exact hd1
    | (change _ < 2 ^ w
       omega)

private structure WorkPathTripleArgs where
  env : NodeSubEnv
  level : ℕ
  zId : ℕ
  mode : ℕ
  prevId : ℕ
  deriving DecidableEq
private word_enc_structure encWorkPathTripleArgs : WorkPathTripleArgs where
  env : encNodeSubEnv, level : wordWords, zId : wordWords, mode : wordWords, prevId : wordWords
private instance : WordEncoding WorkPathTripleArgs := ⟨37, encWorkPathTripleArgs⟩

private def writeWorkPathTripleGenProg (a : WorkPathTripleArgs) : Memory.Prog Unit := do
  writeWorkPathFieldGenProg (⟨a.env, a.level, 1⟩, a.zId)
  writeWorkPathFieldGenProg (⟨a.env, a.level, 2⟩, a.mode)
  writeWorkPathFieldGenProg (⟨a.env, a.level, 3⟩, a.prevId)

private def WriteWorkPathTriplePre (w : ℕ) (a : WorkPathTripleArgs) (s : Memory.State) : Prop :=
  WorkPathFieldPre w ⟨a.env, a.level, 1⟩ s ∧ WorkPathFieldPre w ⟨a.env, a.level, 2⟩ s ∧
  WorkPathFieldPre w ⟨a.env, a.level, 3⟩ s

private theorem realizes_writeWorkPathTripleGen :
    Realizes .exact writeWorkPathTripleGenProg WordEncoding.encode WordEncoding.encode
      WriteWorkPathTriplePre (fun _ _ => 0) := by
  realize [realizes_writeWorkPathFieldGen]
  all_goals
    obtain ⟨h1, h2, h3⟩ := h
    have ⟨h4, _⟩ := workPathFieldPre_arith h1
    repeat rw [clientState_writeWorkPathFieldGenProg]
    first
    | exact h1 | exact workPathFieldPre_with_mem h2 _ | exact workPathFieldPre_with_mem h3 _
    | (change _ < 2 ^ w
       omega)

private structure DelDownState where
  level : ℕ
  keyId : ℕ
  deriving DecidableEq
private word_enc_structure encDelDownState : DelDownState where
  level : wordWords, keyId : wordWords
private instance : WordEncoding DelDownState := ⟨2, encDelDownState⟩

private def delDownStepGenProg : NodeSubEnv × DelDownState → Memory.Prog DelDownState
  | (ns, st) => do
    let u ← readWorkPathFieldGenProg ⟨ns, st.level, 0⟩
    let we ← buildNodeWaitEnvGenProg ((waitParamsOfSub ns, st.level), u)
    let lk ← waitLookupGenProg (we, st.keyId)
    if lk.1 = 1 then do
      writeWorkPathTripleGenProg ⟨ns, st.level, st.keyId, 0, lk.2⟩
      pure ⟨st.level - 1, lk.2⟩
    else do
      let prev ← waitPeekPrevGenProg we
      writeWorkPathTripleGenProg ⟨ns, st.level, st.keyId, 1, prev⟩
      pure ⟨st.level - 1, prev⟩

private def DelDownStepPre (w : ℕ) : NodeSubEnv × DelDownState → Memory.State → Prop
  | (ns, st), s =>
    let u := (Memory.spec 0).clientResult s (readWorkPathFieldGenProg ⟨ns, st.level, 0⟩)
    let we := (Memory.spec 0).clientResult s
      (buildNodeWaitEnvGenProg ((waitParamsOfSub ns, st.level), u))
    let pl := waitLookupGenProg (we, st.keyId)
    let s₁ := (Memory.spec 0).clientState s pl
    1 ≤ st.level ∧ WorkPathFieldPre w ⟨ns, st.level, 0⟩ s ∧
    BuildNodeWaitEnvPre w ((waitParamsOfSub ns, st.level), u) s ∧
    WaitKeyPre w (we, st.keyId) s ∧
    (∀ mode prev, WriteWorkPathTriplePre w ⟨ns, st.level, st.keyId, mode, prev⟩ s₁) ∧
    (((Memory.spec 0).clientResult s pl).1 ≠ 1 → WaitPopPre w we s₁)

private theorem realizes_delDownStepGen :
    Realizes .exact delDownStepGenProg WordEncoding.encode WordEncoding.encode
      DelDownStepPre (fun _ _ => 0) := by
  realize [realizes_readWorkPathFieldGen, realizes_buildNodeWaitEnvGen, realizes_waitLookupGen,
    realizes_waitPeekPrevGen, realizes_writeWorkPathTripleGen]
  all_goals
    rcases d with ⟨ns, st⟩
    obtain ⟨h1, hr, hwe, hlk, hwr, hpk⟩ := h
    have ⟨h4, _⟩ := workPathFieldPre_arith hr
    repeat rw [clientState_readWorkPathFieldGenProg] at *
    repeat rw [(buildNodeWaitEnv_state_and_cost _ _ _ _).1] at *
    try rw [clientState_waitPeekPrevGenProg]
    first
    | exact h1 | exact hr | exact hwe | exact hlk | exact hwr _ _ | exact hpk ‹_›
    | (change _ < 2 ^ w
       omega)

private def delDownLoopGenProg : (NodeSubEnv × DelDownState) × ℕ → Memory.Prog DelDownState :=
  fun ((ns, st₀), fuel) => iterate delDownStepGenProg ns fuel st₀

private theorem realizes_delDownLoopGen :
    Realizes .exact delDownLoopGenProg WordEncoding.encode WordEncoding.encode
      (fun w ((ns, st₀), fuel) s =>
        iterationSafe delDownStepGenProg DelDownStepPre w ns fuel st₀ s) (fun _ _ => 0) :=
  Realizes.iterate₀ (WordEncoding.encode (α := NodeSubEnv))
    (WordEncoding.encode (α := DelDownState)) realizes_delDownStepGen fun ⟨ns, st⟩ s => by
      dsimp only [delDownStepGenProg]
      prog_cost [memoryCost_readWorkPathFieldGenProg]

private structure DelUpRow where
  uPrev : ℕ
  uCur : ℕ
  zId : ℕ
  mode : ℕ
  prevId : ℕ
  deriving DecidableEq
private word_enc_structure encDelUpRow : DelUpRow where
  uPrev : wordWords, uCur : wordWords, zId : wordWords, mode : wordWords, prevId : wordWords
private instance : WordEncoding DelUpRow := ⟨5, encDelUpRow⟩

private def delUpReadRowGenProg : NodeSubEnv × ℕ → Memory.Prog DelUpRow
  | (ns, ℓ) => do
    let uPrev ← readWorkPathFieldGenProg ⟨ns, ℓ - 1, 0⟩
    let uCur ← readWorkPathFieldGenProg ⟨ns, ℓ, 0⟩
    let zId ← readWorkPathFieldGenProg ⟨ns, ℓ, 1⟩
    let mode ← readWorkPathFieldGenProg ⟨ns, ℓ, 2⟩
    let prevId ← readWorkPathFieldGenProg ⟨ns, ℓ, 3⟩
    pure ⟨uPrev, uCur, zId, mode, prevId⟩

private def DelUpReadRowPre (w : ℕ) (p : NodeSubEnv × ℕ) (s : Memory.State) : Prop :=
  1 ≤ p.2 ∧ WorkPathFieldPre w ⟨p.1, p.2 - 1, 0⟩ s ∧
  ∀ fld < 4, WorkPathFieldPre w ⟨p.1, p.2, fld⟩ s

private theorem realizes_delUpReadRowGen :
    Realizes .exact delUpReadRowGenProg WordEncoding.encode WordEncoding.encode
      DelUpReadRowPre (fun _ _ => 0) := by
  realize [realizes_readWorkPathFieldGen]
  all_goals
    rcases d with ⟨ns, ℓ⟩
    obtain ⟨h1, hp0, hc⟩ := h
    have ⟨h4, _⟩ := workPathFieldPre_arith (hc 0 (by decide))
    repeat rw [clientState_readWorkPathFieldGenProg]
    first
    | exact h1 | exact hp0 | exact hc _ (by decide)
    | (change _ < 2 ^ w
       omega)

private structure DelUpEnv where
  sub : SubQueryEnv
  mmRep : MinimapReplaceLayout
  deriving DecidableEq
private word_enc_structure encDelUpEnv : DelUpEnv where
  sub : encSubQueryEnv, mmRep : encMinimapReplaceLayout
private instance : WordEncoding DelUpEnv := ⟨49, encDelUpEnv⟩

private structure DelUpState where
  level : ℕ
  quot : ℕ
  val : ℕ
  deriving DecidableEq
private word_enc_structure encDelUpState : DelUpState where
  level : wordWords, quot : wordWords, val : wordWords
private instance : WordEncoding DelUpState := ⟨3, encDelUpState⟩

private def delUpStepGenProg : DelUpEnv × DelUpState → Memory.Prog DelUpState
  | (env, st) => do
    let row ← delUpReadRowGenProg (env.sub.ns, st.level)
    let cNext ← stepGlobalCoordFwdGenProg
      ⟨env.sub.descEnv, st.level - 1, ⟨row.uPrev, row.prevId, st.quot⟩⟩
    if row.mode = 0 then do
      nodeRemoveWaitSubGenProg ⟨env.sub.ns, st.level, row.uCur, row.zId⟩
      pure ⟨st.level + 1, cNext.quot, st.val⟩
    else do
      let qr ← nodeQuerySubGenProg ⟨env.sub.ns, st.level, row.uCur, row.zId⟩
      nodeReplaceSubGenProg
        ⟨env.sub.ns, env.mmRep, st.level, row.uCur, row.zId, cNext.quot, st.val⟩
      pure ⟨st.level + 1, qr.quot, qr.val⟩

private def DelUpStepPre (w : ℕ) : DelUpEnv × DelUpState → Memory.State → Prop
  | (env, st), s =>
    let pr := delUpReadRowGenProg (env.sub.ns, st.level)
    let row := (Memory.spec 0).clientResult s pr
    let s₁ := (Memory.spec 0).clientState s pr
    let ps := stepGlobalCoordFwdGenProg
      ⟨env.sub.descEnv, st.level - 1, ⟨row.uPrev, row.prevId, st.quot⟩⟩
    let s₂ := (Memory.spec 0).clientState s₁ ps
    let qa : NodeKeySubArgs := ⟨env.sub.ns, st.level, row.uCur, row.zId⟩
    DelUpReadRowPre w (env.sub.ns, st.level) s ∧
    StepGlobalCoordFwdPre w ⟨env.sub.descEnv, st.level - 1, ⟨row.uPrev, row.prevId, st.quot⟩⟩ s₁ ∧
    (row.mode = 0 → NodeRemoveWaitSubPre w qa s₂) ∧
    (row.mode ≠ 0 → NodeQuerySubPre w qa s₂ ∧
      NodeReplaceSubPre w ⟨env.sub.ns, env.mmRep, st.level, row.uCur, row.zId,
        ((Memory.spec 0).clientResult s₁ ps).quot, st.val⟩
        ((Memory.spec 0).clientState s₂ (nodeQuerySubGenProg qa)))

private theorem realizes_delUpStepGen :
    Realizes .exact delUpStepGenProg WordEncoding.encode WordEncoding.encode
      DelUpStepPre (fun _ _ => 0) := by
  realize [realizes_delUpReadRowGen, realizes_stepGlobalCoordFwdGen,
    realizes_nodeRemoveWaitSubGen, realizes_nodeQuerySubGen, realizes_nodeReplaceSubGen]
  all_goals
    rcases d with ⟨env, st⟩
    obtain ⟨hr, hs, hrm, hrp⟩ := h
    have ⟨h1, _, hc⟩ := hr
    obtain ⟨h4, hidx, _⟩ : 4 < 2 ^ w ∧ st.level * 4 + 0 < 2 ^ w ∧ _ :=
      workPathFieldPre_arith (hc 0 (by decide))
    first
    | exact hr | exact h1 | exact hs | exact hrm ‹_› | exact (hrp ‹_›).1 | exact (hrp ‹_›).2
    | (change _ < 2 ^ w
       have : (env, st).2.level = st.level := rfl
       omega)

private def delUpLoopGenProg : (DelUpEnv × DelUpState) × ℕ → Memory.Prog DelUpState :=
  fun ((env, st₀), fuel) => iterate delUpStepGenProg env fuel st₀

private theorem realizes_delUpLoopGen :
    Realizes .exact delUpLoopGenProg WordEncoding.encode WordEncoding.encode
      (fun w ((env, st₀), fuel) s =>
        iterationSafe delUpStepGenProg DelUpStepPre w env fuel st₀ s) (fun _ _ => 0) :=
  Realizes.iterate₀ (WordEncoding.encode (α := DelUpEnv))
    (WordEncoding.encode (α := DelUpState)) realizes_delUpStepGen fun ⟨env, st⟩ s => by
      dsimp only [delUpStepGenProg, delUpReadRowGenProg]
      prog_cost [memoryCost_readWorkPathFieldGenProg]

/-- `66`-word argument record `(env, mmRep, level, rootNode, keyId)` for `deleteFromGenProg`. -/
structure DeleteFromArgs where
  /-- Level-`1` coordinate query and root-forest environment (`58` words). -/
  env : QueryCoordOneEnv
  /-- Shared leaf minimap transition and relocation sub-table layout (`5` words). -/
  mmRep : MinimapReplaceLayout
  /-- Starting deletion level `m₀` (`1 ≤ m₀ ≤ depth`). -/
  level : ℕ
  /-- Level-`1` ancestor root node index `nodeAt 1 x`. -/
  rootNode : ℕ
  /-- Compressed level-`m₀` key ID `idAt m₀ x` to delete. -/
  keyId : ℕ
  deriving DecidableEq

/-- Faithful `66`-word register encoding of `DeleteFromArgs`. -/
word_enc_structure encDeleteFromArgs : DeleteFromArgs where
  env : encQueryCoordOneEnv, mmRep : encMinimapReplaceLayout,
  level : wordWords, rootNode : wordWords, keyId : wordWords
instance : WordEncoding DeleteFromArgs := ⟨66, encDeleteFromArgs⟩

/-- Memory-cost bound for `deleteFromGenProg` from level `m₀`, parameterized by the level-`1`
root-deletion cost `rootCost` (`1044` amortized or `36 * P.rootSlabSize + 852` worst-case) and
the leaf dynamic-matching relocation round count `leafRounds` (charged only when `m₀ = P.depth`). -/
@[expose] def deleteFromCost (P : TreeSchedule) (m₀ rootCost leafRounds : ℕ) : ℕ :=
  (m₀ - 1) * (maxEdgeCost P + 606) + rootCost +
    if m₀ = P.depth then 112 * leafRounds + 108 else 0

/-- Iterative two-pass realization of `DeleteAndGetQuotient` ([LiLiangYuZhou2024, Section 5.3,
Algorithm 3]) from level `a.level` (`1 ≤ a.level ≤ depth`) along pre-staged field-`0` path nodes in
`workPathOff`, returning `(quot, val)` (`0` `rand` calls). -/
def deleteFromGenProg (a : DeleteFromArgs) : Memory.Prog (ℕ × ℕ) := do
  let dn ← delDownLoopGenProg ((a.env.sub.ns, ⟨a.level, a.keyId⟩), a.level - 1)
  let rd ← rootDeleteGenProg (a.env.fe, (a.rootNode, dn.keyId))
  let up ← delUpLoopGenProg ((⟨a.env.sub, a.mmRep⟩, ⟨2, rd.quot, rd.val⟩), a.level - 1)
  pure (up.quot, up.val)

/-- Non-exposed safety domain for `deleteFromGenProg`: `1 ≤ a.level`, downward-pass iteration
safety, level-`1` root-deletion safety, and upward-pass iteration safety. -/
def DeleteFromPre (w : ℕ) (a : DeleteFromArgs) (s : Memory.State) : Prop :=
  let pd := delDownLoopGenProg ((a.env.sub.ns, ⟨a.level, a.keyId⟩), a.level - 1)
  let dn := (Memory.spec 0).clientResult s pd
  let s₁ := (Memory.spec 0).clientState s pd
  let pr := rootDeleteGenProg (a.env.fe, (a.rootNode, dn.keyId))
  let rd := (Memory.spec 0).clientResult s₁ pr
  1 ≤ a.level ∧
  iterationSafe delDownStepGenProg DelDownStepPre w a.env.sub.ns (a.level - 1)
    ⟨a.level, a.keyId⟩ s ∧
  RootPointOpPre w (a.env.fe, (a.rootNode, dn.keyId)) s₁ ∧
  iterationSafe delUpStepGenProg DelUpStepPre w ⟨a.env.sub, a.mmRep⟩ (a.level - 1)
    ⟨2, rd.quot, rd.val⟩ ((Memory.spec 0).clientState s₁ pr)

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for `deleteFromGenProg`. -/
theorem realizes_deleteFromGen :
    Realizes .exact deleteFromGenProg WordEncoding.encode WordEncoding.encode
      DeleteFromPre (fun _ _ => 0) := by
  realize [realizes_delDownLoopGen, realizes_rootDeleteGen, realizes_delUpLoopGen]
  all_goals
    obtain ⟨h1, hdn, hrd, hup⟩ := h
    have ⟨_, _, _, _, _, _, _, _, _, _, _, hv, _⟩ := hrd
    have h2w : 2 < 2 ^ w := Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 2)
      (Nat.pow_le_pow_right Nat.two_pos ((by decide : 2 ≤ 96).trans hv.w_ge))
    first
    | exact h1 | exact hdn | exact hrd | exact hup
    | (change _ < 2 ^ w
       omega)

/-- `67`-word argument record `(env, mmRep, tag, idx)` for `deleteNormalMemGenProg`. -/
structure DeleteNormalArgs where
  /-- External dictionary environment (`60` words). -/
  env : QueryEnv
  /-- Shared leaf minimap transition and relocation sub-table layout (`5` words). -/
  mmRep : MinimapReplaceLayout
  /-- Key-kind tag (`0` for a real key `idx < U`, `1` for a sentinel key `U + idx`). -/
  tag : ℕ
  /-- Key index within the real universe (`< U`) or sentinel range (`< n`). -/
  idx : ℕ
  deriving DecidableEq

/-- Faithful `67`-word register encoding of `DeleteNormalArgs`. -/
word_enc_structure encDeleteNormalArgs : DeleteNormalArgs where
  env : encQueryEnv, mmRep : encMinimapReplaceLayout, tag : wordWords, idx : wordWords
instance : WordEncoding DeleteNormalArgs := ⟨67, encDeleteNormalArgs⟩

/-- Normal-path deletion of a present internal key ([LiLiangYuZhou2024, Section 5.3, Algorithm 3]):
records `(a.tag, a.idx)`'s path via `recordKeyPathGenProg`, then invokes `deleteFromGenProg` at
`depth` (`0` `rand` calls). -/
def deleteNormalMemGenProg (a : DeleteNormalArgs) : Memory.Prog Unit := do
  let rk ← recordKeyPathGenProg ⟨a.env.coordOne.sub, a.env.univ, a.env.branchBits0, a.tag, a.idx⟩
  let _ ← deleteFromGenProg
    ⟨a.env.coordOne, a.mmRep, a.env.coordOne.sub.ns.ls.depth, rk.1, rk.2⟩
  pure ()

/-- Non-exposed safety domain for `deleteNormalMemGenProg`: path-recording safety followed by
`DeleteFromPre` at `depth`. -/
def DeleteNormalMemPre (w : ℕ) (a : DeleteNormalArgs) (s : Memory.State) : Prop :=
  let ra : RecordKeyPathArgs := ⟨a.env.coordOne.sub, a.env.univ, a.env.branchBits0, a.tag, a.idx⟩
  let pr := recordKeyPathGenProg ra
  let rk := (Memory.spec 0).clientResult s pr
  RecordKeyPathPre w ra s ∧
  DeleteFromPre w ⟨a.env.coordOne, a.mmRep, a.env.coordOne.sub.ns.ls.depth, rk.1, rk.2⟩
    ((Memory.spec 0).clientState s pr)

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for
`deleteNormalMemGenProg`. -/
theorem realizes_deleteNormalMemGen :
    Realizes .exact deleteNormalMemGenProg WordEncoding.encode WordEncoding.encode
      DeleteNormalMemPre (fun _ _ => 0) := by
  realize [realizes_recordKeyPathGen, realizes_deleteFromGen]
  all_goals first | exact h.1 | exact h.2

/-! ## Section 2: Pure Deletion Chain, Cost Potential, and Stack Helpers -/

private def delUpPot (P : TreeSchedule) (m₀ leafExtra k : ℕ) : ℕ :=
  if k + 1 < P.depth ∧ m₀ = P.depth then leafExtra else 0

private theorem deleteFrom_cost_eq (P : TreeSchedule) (m₀ rootCost leafRounds : ℕ) :
    166 * (m₀ - 1) + (rootCost +
      (delUpPot P m₀ (112 * leafRounds + 108) 0 + (maxEdgeCost P + 440) * (m₀ - 1))) =
      deleteFromCost P m₀ rootCost leafRounds := by
  have h0 : delUpPot P m₀ (112 * leafRounds + 108) 0 =
      if m₀ = P.depth then 112 * leafRounds + 108 else 0 := by
    dsimp only [delUpPot]
    by_cases hm : m₀ = P.depth
    · rw [ite_eq_left ⟨P.two_le_depth, hm⟩, ite_eq_left hm]
    · rw [ite_eq_right (fun h => hm h.2), ite_eq_right hm]
  have hmul : 166 * (m₀ - 1) + (maxEdgeCost P + 440) * (m₀ - 1) =
      (m₀ - 1) * (maxEdgeCost P + 606) := by
    rw [← Nat.add_mul, Nat.mul_comm,
      show 166 + (maxEdgeCost P + 440) = maxEdgeCost P + 606 by omega]
  rw [h0, deleteFromCost, ← hmul]
  omega

section PureChain

variable {P : TreeSchedule}
  {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
  {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}

private abbrev DelLoads (seeds : P.SeedAssignment) (d : P.PaddedDict) (x : Fin P.paddedUniv)
    (m₀ : ℕ) (hm₀ : m₀ ≤ P.depth) : Prop :=
  ∀ j, 2 ≤ j → (hj : j ≤ m₀) →
    P.nLow j < (seeds.activeAt (P.paddedDom d) j (hj.trans hm₀)
      (seeds.nodeAt j (hj.trans hm₀) x)).card

private noncomputable abbrev delWaitAt (st : P.TreeState) (x : Fin P.paddedUniv)
    (p : ℕ) (h1 : 1 ≤ p) (hp : p + 1 ≤ P.depth) :=
  st.nodeWait (p + 1) (Nat.succ_le_succ h1) hp (st.seeds.nodeAt (p + 1) hp x)

private theorem leaves_nodeAt_cast (st : P.TreeState) (x : Fin P.paddedUniv)
    {j : ℕ} (hj : j ≤ P.depth) (heq : j = P.depth) :
    st.leaves (heq ▸ st.seeds.nodeAt j hj x) = st.leaves (st.seeds.nodeAt P.depth le_rfl x) := by
  subst j
  rfl

private theorem delUpPot_step {st' : P.TreeState} {x : Fin P.paddedUniv} {m₀ k cBr : ℕ}
    (hk : k + 2 ≤ m₀) (hm₀ : m₀ ≤ P.depth) (hlv : st'.leaves = st.leaves)
    (hc : cBr ≤ 54 + if hlt : k + 2 < P.depth then 280 else
      112 * DynamicMatching.rounds scheme (st'.leaves (Nat.le_antisymm (hk.trans hm₀)
        (Nat.not_lt.mp hlt) ▸ st.seeds.nodeAt (k + 2) (hk.trans hm₀) x)).dom + 388) :
    let ex := 112 * DynamicMatching.rounds scheme
      (st.leaves (st.seeds.nodeAt P.depth le_rfl x)).dom + 108
    10 + (96 + (routerRoundCostBound P (k + 1) P.cap + idCompressorCostBound P (k + 2) P.cap) +
      cBr) + delUpPot P m₀ ex (k + 1) ≤ delUpPot P m₀ ex k + (maxEdgeCost P + 440) := by
  have he := edgeCost_le_maxEdgeCost P (j := k + 1) (hk.trans hm₀)
  rw [show k + 1 + 1 = k + 2 from rfl] at he
  dsimp only [delUpPot]
  by_cases hlt : k + 2 < P.depth
  · rw [dite_eq_left hlt] at hc
    by_cases hm : m₀ = P.depth
    · rw [ite_eq_left ⟨hlt, hm⟩, ite_eq_left ⟨Nat.lt_of_succ_lt hlt, hm⟩]
      omega
    · rw [ite_eq_right (fun h => hm h.2), ite_eq_right (fun h => hm h.2)]
      omega
  · have heq := Nat.le_antisymm (hk.trans hm₀) (Nat.not_lt.mp hlt)
    have hm : m₀ = P.depth := le_antisymm hm₀ (heq ▸ hk)
    rw [dite_eq_right hlt, hlv, leaves_nodeAt_cast st x (hk.trans hm₀) heq] at hc
    rw [ite_eq_right (fun h => hlt h.1), ite_eq_left ⟨by omega, hm⟩]
    omega

private structure DelChainAt (seeds : P.SeedAssignment) (d : P.PaddedDict)
    (storeLvl : Fin P.paddedUniv → ℕ) (x : Fin P.paddedUniv)
    (ℓ : ℕ) (hℓ : ℓ ≤ P.depth) (y : Fin P.paddedUniv) : Prop where
  mem : y ∈ P.paddedDom d
  node_eq : seeds.nodeAt ℓ hℓ y = seeds.nodeAt ℓ hℓ x
  sl_le : storeLvl y ≤ ℓ

private theorem DelChainAt.parent {seeds : P.SeedAssignment} {x y : Fin P.paddedUniv}
    {m : ℕ} {hm : m + 1 ≤ P.depth}
    (hy : y ∈ seeds.activeAt (P.paddedDom d) (m + 1) hm (seeds.nodeAt (m + 1) hm x))
    (hsl : storeLvl y < m + 1) :
    DelChainAt seeds d storeLvl x m (Nat.le_of_succ_le hm) y :=
  let ⟨hmem, hnd⟩ := TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hy
  ⟨hmem, (seeds.parentNode_nodeAt hm y).symm.trans
    ((congrArg (P.parentNode m) hnd).trans (seeds.parentNode_nodeAt hm x)), Nat.lt_succ_iff.mp hsl⟩

private theorem DelChainAt.query_eq (hwf : st.WellFormedPadded scheme d storeLvl)
    {x z : Fin P.paddedUniv} {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (hz : DelChainAt st.seeds d storeLvl x ℓ hℓ z) (hge : ℓ ≤ storeLvl z) :
    ∃ vz, st.nodeQuery scheme ℓ h1 hℓ (st.seeds.nodeAt ℓ hℓ x) (st.seeds.idAt ℓ h1 hℓ z) =
      some (st.seeds.quotAt ℓ h1 hℓ z, vz) :=
  let ⟨vz, hdz⟩ := Option.isSome_iff_exists.mp ((P.mem_paddedDom_iff d z).mp hz.mem)
  ⟨vz, hwf.query_eq_of_storeLvl ℓ h1 hℓ _ z vz hdz hz.node_eq (le_antisymm hz.sl_le hge)⟩

private theorem nodeWait_miss_spec (hwf : st.WellFormedPadded scheme d storeLvl)
    {x z : Fin P.paddedUniv} {k : ℕ} (hk : k + 2 ≤ P.depth)
    (hz : DelChainAt st.seeds d storeLvl x (k + 2) hk z)
    (hload : P.nLow (k + 2) <
      (st.seeds.activeAt (P.paddedDom d) (k + 2) hk (st.seeds.nodeAt (k + 2) hk x)).card)
    (hlk : (delWaitAt st x (k + 1) (Nat.succ_pos k) hk).lookup
      (st.seeds.idAt (k + 2) (Nat.succ_pos (k + 1)) hk z) = none) :
    let h1 : 1 ≤ k + 1 := Nat.succ_pos k
    let h2 : 2 ≤ k + 2 := Nat.succ_le_succ h1
    let hlt : k + 1 < P.depth := hk
    let uP := st.seeds.nodeAt (k + 1) hlt.le x
    let u := st.seeds.nodeAt (k + 2) hk x
    let idz := st.seeds.idAt (k + 2) (Nat.succ_pos (k + 1)) hk z
    let wl := delWaitAt st x (k + 1) h1 hk
    let dom := st.nodeDom (k + 2) (Nat.one_le_of_lt h2) hk u
    ∃ (vz : Fin P.valBound) (hne : wl.dom.Nonempty) (yC : Fin (2 ^ P.idBits (k + 2)))
      (yP : Fin (2 ^ P.idBits (k + 1)))
      (wt' : WaitingList (P.idBits (k + 2)) (P.idBits (k + 1)) (P.waitCap (k + 2)))
      (y : Fin P.paddedUniv),
      st.nodeQuery scheme (k + 2) (Nat.one_le_of_lt h2) hk u idz =
        some (st.seeds.quotAt (k + 2) (Nat.succ_pos (k + 1)) hk z, vz) ∧
      idz ∈ dom ∧ wl.pop hne = ((yC, yP), wt') ∧ yC ∉ dom.erase idz ∧
      DelChainAt st.seeds d storeLvl x (k + 1) hlt.le y ∧
      yP = st.seeds.idAt (k + 1) h1 hlt.le y ∧
      (let res := st.deleteAndGetQuotient scheme (k + 1) h1 hlt.le uP yP
       st.deleteAndGetQuotient scheme (k + 2) (Nat.succ_pos (k + 1)) hk u idz =
         (res.1.replaceAtNode scheme (k + 2) h2 hk u wt' idz yC
           ((st.seeds.stepCoordEquiv h1 hlt ⟨uP, yP, deleteQuot res⟩).quot, deleteVal res),
           st.seeds.quotAt (k + 2) (Nat.succ_pos (k + 1)) hk z, vz)) := by
  intro h1 h2 hlt uP u idz wl dom
  have hz_act := TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨hz.mem, hz.node_eq⟩
  have hge := hwf.nodeWait_lookup_none h2 hk hz_act hlk
  obtain ⟨vz, hq⟩ := hz.query_eq hwf (Nat.one_le_of_lt h2) hk hge
  have hdom := hwf.dom_eq (k + 2) (Nat.one_le_of_lt h2) hk u
  have hne : wl.dom.Nonempty := hwf.nodeWait_dom_nonempty h2 hk hload
  have hps := hwf.nodeWait_pop_spec h2 hk u hne
  rcases hpop : (st.nodeWait (k + 2) h2 hk u).pop hne with ⟨⟨yC, yP⟩, wt'⟩
  rw [hpop] at hps
  obtain ⟨y, _, hy_act, _, hysl, hyc, hyp⟩ := hps
  refine ⟨vz, hne, yC, yP, wt', y, hq, ?_,
    hpop, fun hmem => ?_, DelChainAt.parent hy_act hysl, hyp.symm, ?_⟩
  · dsimp only [dom]
    rw [hdom]
    exact (st.seeds.mem_image_idAt_filter_iff hwf.goodSeeds (Nat.one_le_of_lt h2) hk hz_act).mpr
      (le_antisymm hz.sl_le hge)
  · have hmem' := Finset.mem_of_mem_erase hmem
    dsimp only [dom] at hmem'
    rw [hdom, ← hyc] at hmem'
    exact hysl.ne ((st.seeds.mem_image_idAt_filter_iff hwf.goodSeeds (Nat.one_le_of_lt h2) hk
      hy_act).mp hmem')
  · rw [st.deleteAndGetQuotient_succ_succ]
    dsimp only [u, idz, uP, delWaitAt] at hlk hpop ⊢
    rw [hlk]
    dsimp only
    rw [dite_eq_left hne]
    dsimp only [WaitingList.popEntry]
    rw [hq, Option.getD_some, hpop, st.seeds.parentNode_nodeAt hk x]

private theorem nodeWait_hit_spec (hwf : st.WellFormedPadded scheme d storeLvl)
    {x z : Fin P.paddedUniv} {k : ℕ} (hk : k + 2 ≤ P.depth)
    (hz : DelChainAt st.seeds d storeLvl x (k + 2) hk z) {pv : Fin (2 ^ P.idBits (k + 1))}
    (hlk : (delWaitAt st x (k + 1) (Nat.succ_pos k) hk).lookup
      (st.seeds.idAt (k + 2) (Nat.succ_pos (k + 1)) hk z) = some pv) :
    let h1 : 1 ≤ k + 1 := Nat.succ_pos k
    let hlt : k + 1 < P.depth := hk
    let uP := st.seeds.nodeAt (k + 1) hlt.le x
    let u := st.seeds.nodeAt (k + 2) hk x
    let idz := st.seeds.idAt (k + 2) (Nat.succ_pos (k + 1)) hk z
    let res := st.deleteAndGetQuotient scheme (k + 1) h1 hlt.le uP pv
    DelChainAt st.seeds d storeLvl x (k + 1) hlt.le z ∧ pv = st.seeds.idAt (k + 1) h1 hlt.le z ∧
    st.deleteAndGetQuotient scheme (k + 2) (Nat.succ_pos (k + 1)) hk u idz =
      (res.1.removeWaitAtNode (k + 2) (Nat.succ_le_succ h1) hk u idz,
        (st.seeds.stepCoordEquiv h1 hlt ⟨uP, pv, deleteQuot res⟩).quot, deleteVal res) := by
  intro h1 hlt uP u idz res
  have hact := TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨hz.mem, hz.node_eq⟩
  obtain ⟨hsl, hid⟩ := hwf.nodeWait_lookup_some (Nat.succ_le_succ h1) hk hact hlk
  refine ⟨DelChainAt.parent hact hsl, hid.symm, ?_⟩
  rw [st.deleteAndGetQuotient_succ_succ]
  dsimp only [u, idz, uP, res, delWaitAt] at hlk ⊢
  rw [hlk]
  dsimp only
  rw [st.seeds.parentNode_nodeAt hk x]

private abbrev DelStepOk (st : P.TreeState) (x : Fin P.paddedUniv)
    (ch : ℕ → Fin P.paddedUniv) (p : ℕ) (h1 : 1 ≤ p) (hp : p + 1 ≤ P.depth) : Prop :=
  let wl := delWaitAt st x p h1 hp
  let idz := st.seeds.idAt (p + 1) (Nat.succ_pos p) hp (ch (p + 1))
  let idp := st.seeds.idAt p h1 (Nat.le_of_succ_le hp) (ch p)
  (∀ pv, wl.lookup idz = some pv → pv = idp) ∧
  (wl.lookup idz = none → ∃ hne : wl.dom.Nonempty, (wl.popEntry hne).2 = idp)

private structure IsDelChain (st : P.TreeState) (d : P.PaddedDict)
    (storeLvl : Fin P.paddedUniv → ℕ) (x : Fin P.paddedUniv) (m₀ : ℕ) (hm₀ : m₀ ≤ P.depth)
    (y₀ : Fin P.paddedUniv) (ch : ℕ → Fin P.paddedUniv) : Prop where
  top : ch m₀ = y₀
  at_lvl : ∀ j, 1 ≤ j → (hj : j ≤ m₀) → DelChainAt st.seeds d storeLvl x j (hj.trans hm₀) (ch j)
  step : ∀ p (h1 : 1 ≤ p) (hp : p + 1 ≤ m₀), DelStepOk st x ch p h1 (hp.trans hm₀)

private theorem IsDelChain.extend {x y₀ y' : Fin P.paddedUniv} {m : ℕ} (hm : m + 1 ≤ P.depth)
    {ch : ℕ → Fin P.paddedUniv} (hch : IsDelChain st d storeLvl x m (Nat.le_of_succ_le hm) y' ch)
    (hy : DelChainAt st.seeds d storeLvl x (m + 1) hm y₀) (h1 : 1 ≤ m)
    (hs : ∀ pv, (delWaitAt st x m h1 hm).lookup (st.seeds.idAt (m + 1) (Nat.succ_pos m) hm y₀) =
      some pv → pv = st.seeds.idAt m h1 (Nat.le_of_succ_le hm) y')
    (hn : (delWaitAt st x m h1 hm).lookup (st.seeds.idAt (m + 1) (Nat.succ_pos m) hm y₀) = none →
      ∃ hne, ((delWaitAt st x m h1 hm).popEntry hne).2 =
        st.seeds.idAt m h1 (Nat.le_of_succ_le hm) y') :
    IsDelChain st d storeLvl x (m + 1) hm y₀ (Function.update ch (m + 1) y₀) := by
  refine ⟨Function.update_self _ _ _, fun j hj1 hj => ?_, fun p hp1 hp => ?_⟩
  · rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · rw [Function.update_of_ne hlt.ne]
      exact hch.at_lvl j hj1 (Nat.lt_succ_iff.mp hlt)
    · rwa [Function.update_self]
  · dsimp only [DelStepOk]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hp) with hlt | rfl
    · rw [Function.update_of_ne (Nat.succ_lt_succ hlt).ne,
        Function.update_of_ne (hlt.trans (Nat.lt_succ_self _)).ne]
      exact hch.step p hp1 hlt
    · rw [Function.update_self, Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self _)), hch.top]
      exact ⟨hs, hn⟩

private theorem exists_delChain (hwf : st.WellFormedPadded scheme d storeLvl)
    (x : Fin P.paddedUniv) :
    ∀ (m₀ : ℕ) (_h1 : 1 ≤ m₀) (hm₀ : m₀ ≤ P.depth) (y₀ : Fin P.paddedUniv),
      DelChainAt st.seeds d storeLvl x m₀ hm₀ y₀ → DelLoads st.seeds d x m₀ hm₀ →
      ∃ ch, IsDelChain st d storeLvl x m₀ hm₀ y₀ ch
  | 0, h1, _, _, _, _ => absurd h1 (Nat.not_succ_le_zero 0)
  | 1, _, _, y₀, hy, _ => ⟨fun _ => y₀, rfl, fun j hj1 hj => by
      obtain rfl : j = 1 := le_antisymm hj hj1
      exact hy, fun _ hp1 hp => absurd ((Nat.succ_le_succ hp1).trans hp) (by decide)⟩
  | k + 2, _, hm, y₀, hy, hld => by
    have h1 : 1 ≤ k + 1 := Nat.succ_pos k
    have hld' := fun j hj2 (hj : j ≤ k + 1) => hld j hj2 (Nat.le_succ_of_le hj)
    rcases hlk : (delWaitAt st x (k + 1) h1 hm).lookup
        (st.seeds.idAt (k + 2) (Nat.succ_pos (k + 1)) hm y₀) with _ | pv
    · obtain ⟨_, hne, _, _, _, y, _, _, hpop, _, hy', hyp, _⟩ :=
        nodeWait_miss_spec hwf hm hy (hld _ (Nat.succ_le_succ h1) le_rfl) hlk
      obtain ⟨ch, hch⟩ := exists_delChain hwf x (k + 1) h1 (Nat.le_of_succ_le hm) y hy' hld'
      exact ⟨_, hch.extend hm hy h1
        (fun _ hs => (Option.some_ne_none _ (hs.symm.trans hlk)).elim)
        (fun _ => ⟨hne, by rw [WaitingList.popEntry, hpop, hyp]⟩)⟩
    · obtain ⟨hy', hid, _⟩ := nodeWait_hit_spec hwf hm hy hlk
      obtain ⟨ch, hch⟩ := exists_delChain hwf x (k + 1) h1 (Nat.le_of_succ_le hm) y₀ hy' hld'
      exact ⟨_, hch.extend hm hy h1
        (fun _ hs => (Option.some.inj (hs.symm.trans hlk)).trans hid)
        (fun hn => (Option.some_ne_none _ (hlk.symm.trans hn)).elim)⟩

end PureChain

private def delModeOf {α : Type} : Option α → ℕ
  | some _ => 0
  | none => 1

private def delLkVal {m : ℕ} : Option (Fin m) → ℕ × ℕ
  | none => (0, 0)
  | some v => (1, v.val)

private abbrev delDownTailProg (ns : NodeSubEnv) (we : WaitListEnv) (ℓ zId : ℕ) (lk : ℕ × ℕ) :
    Memory.Prog DelDownState :=
  if lk.1 = 1 then do
    writeWorkPathTripleGenProg ⟨ns, ℓ, zId, 0, lk.2⟩
    pure ⟨ℓ - 1, lk.2⟩
  else do
    let prev ← waitPeekPrevGenProg we
    writeWorkPathTripleGenProg ⟨ns, ℓ, zId, 1, prev⟩
    pure ⟨ℓ - 1, prev⟩

private abbrev delUpTailProg (ns : NodeSubEnv) (mmRep : MinimapReplaceLayout)
    (ℓ uCur zId mode qNext vPrev : ℕ) : Memory.Prog DelUpState :=
  if mode = 0 then do
    nodeRemoveWaitSubGenProg ⟨ns, ℓ, uCur, zId⟩
    pure ⟨ℓ + 1, qNext, vPrev⟩
  else do
    let qr ← nodeQuerySubGenProg ⟨ns, ℓ, uCur, zId⟩
    nodeReplaceSubGenProg ⟨ns, mmRep, ℓ, uCur, zId, qNext, vPrev⟩
    pure ⟨ℓ + 1, qr.quot, qr.val⟩

section Canon

variable {U V n R p_min q_min p_max q_max w base padCard : ℕ}
  {h : ValidRegime U V n R p_min q_min p_max q_max}
  {scheme : DynamicMatching.Scheme
    (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
    ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
  {st : (canonicalSchedule h).TreeState} {d : (canonicalSchedule h).PaddedDict}
  {storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ}

private abbrev wpRead (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base ℓ fld : ℕ) (mem : ℕ → ℕ) : ℕ :=
  readBitsAt (canonicalTreeLayout h w base).mm.streamBase
    (workPathBitOff (nodeSubEnvOf (canonicalTreeLayout h w base)) ℓ fld)
    (descFieldBits (canonicalSchedule h)) w mem

private abbrev preForestSet (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base : ℕ) : Set ℕ :=
  let sb := (canonicalTreeLayout h w base).mm.streamBase
  Set.Ico sb (sb + packedWords (forestBitOffOf (canonicalSchedule h)) 1 w)

private abbrev delModSet (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base : ℕ) : Set ℕ :=
  let sb := (canonicalTreeLayout h w base).mm.streamBase
  Set.Ico base (base + scratchWords (canonicalSchedule h) w) ∪
    Set.Ico sb (sb + packedWords (layoutTotalBits h) 1 w)

private theorem preForest_sub_delMod (h : ValidRegime U V n R p_min q_min p_max q_max) :
    preForestSet h w base ⊆ delModSet h w base :=
  (forest_ico_subset_stream h).trans Set.subset_union_right

private abbrev DelNodes (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ)
    (seeds : (canonicalSchedule h).SeedAssignment) (x : Fin (canonicalSchedule h).paddedUniv)
    (m₀ : ℕ) (hm₀ : m₀ ≤ (canonicalSchedule h).depth) (mem : ℕ → ℕ) : Prop :=
  ∀ j, 1 ≤ j → (hj : j ≤ m₀) → wpRead h w base j 0 mem = (seeds.nodeAt j (hj.trans hm₀) x).val

private abbrev WorkPathSliceEq (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ)
    (mem mem' : ℕ → ℕ) : Prop :=
  ∀ off width, workPathOffOf (canonicalSchedule h) ≤ off →
    off + width ≤ forestBitOffOf (canonicalSchedule h) →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem

private def DelStackOk (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ)
    (st : (canonicalSchedule h).TreeState) (x : Fin (canonicalSchedule h).paddedUniv)
    (ch : ℕ → Fin (canonicalSchedule h).paddedUniv)
    (lo m₀ : ℕ) (hm₀ : m₀ ≤ (canonicalSchedule h).depth) (mem₀ mem : ℕ → ℕ) : Prop :=
  (∀ j fld, j ≤ (canonicalSchedule h).depth → fld < 4 → (fld = 0 ∨ j < 2 ∨ m₀ < j) →
    wpRead h w base j fld mem = wpRead h w base j fld mem₀) ∧
  (∀ p (h1 : 1 ≤ p), lo ≤ p → (hp : p + 1 ≤ m₀) →
    let hpd := hp.trans hm₀
    let idz := st.seeds.idAt (p + 1) (Nat.succ_pos p) hpd (ch (p + 1))
    wpRead h w base (p + 1) 1 mem = idz.val ∧
    wpRead h w base (p + 1) 2 mem = delModeOf ((delWaitAt st x p h1 hpd).lookup idz) ∧
    wpRead h w base (p + 1) 3 mem = (st.seeds.idAt p h1 (Nat.le_of_succ_le hpd) (ch p)).val)

private theorem DelStackOk.of_frame {lo m₀ : ℕ} {x : Fin (canonicalSchedule h).paddedUniv}
    {ch : ℕ → Fin (canonicalSchedule h).paddedUniv}
    {hm₀ : m₀ ≤ (canonicalSchedule h).depth} {mem₀ mem mem' : ℕ → ℕ}
    (hsk : DelStackOk h w base st x ch lo m₀ hm₀ mem₀ mem)
    (hfr : WorkPathSliceEq h w base mem mem') :
    DelStackOk h w base st x ch lo m₀ hm₀ mem₀ mem' := by
  have hslot (j fld : ℕ) (hj : j ≤ (canonicalSchedule h).depth) (hf : fld < 4) :
      wpRead h w base j fld mem' = wpRead h w base j fld mem :=
    let ⟨hlo, hhi, hrf⟩ := workPathBitOff_bounds h w base hj hf
    hfr _ _ hlo (hhi.trans hrf)
  refine ⟨fun j fld hj hf hc => (hslot j fld hj hf).trans (hsk.1 j fld hj hf hc),
    fun p h1 hlp hp => ?_⟩
  obtain ⟨r1, r2, r3⟩ := hsk.2 p h1 hlp hp
  exact ⟨(hslot _ 1 (hp.trans hm₀) (by decide)).trans r1,
    (hslot _ 2 (hp.trans hm₀) (by decide)).trans r2,
    (hslot _ 3 (hp.trans hm₀) (by decide)).trans r3⟩

private theorem writeWorkPathTriple_spec {ℓ v1 v2 v3 : ℕ} {s : Memory.State} (hU : U ≤ 2 ^ w)
    (hfr : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s.frontier)
    (hwf : Memory.WellFormed w s) (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (hℓ : ℓ ≤ (canonicalSchedule h).depth) (hv1 : v1 < 2 ^ descFieldBits (canonicalSchedule h))
    (hv2 : v2 < 2 ^ descFieldBits (canonicalSchedule h))
    (hv3 : v3 < 2 ^ descFieldBits (canonicalSchedule h)) :
    let arg : WorkPathTripleArgs := ⟨nodeSubEnvOf (canonicalTreeLayout h w base), ℓ, v1, v2, v3⟩
    WriteWorkPathTriplePre w arg s ∧
    Memory.FramedTriple w s (writeWorkPathTripleGenProg arg) 12 (preForestSet h w base) fun _ t =>
      CanonicalCoordPost h w base padCard scheme st s () () t ∧
      wpRead h w base ℓ 1 t.mem = v1 ∧ wpRead h w base ℓ 2 t.mem = v2 ∧
      wpRead h w base ℓ 3 t.mem = v3 ∧
      ∀ j f, f < 4 → (ℓ ≠ j ∨ f = 0) → wpRead h w base j f t.mem = wpRead h w base j f s.mem := by
  obtain ⟨hp1, hw1, hc1, hs1, hd1⟩ :=
    canonical_pathField_write hU hfr hwf hrep hℓ (fld := 1) (by decide) hv1
  obtain ⟨hp2, hw2, hc2, hs2, hd2⟩ := canonical_pathField_write hU
    (hfr.trans_eq hc1.frontier_eq.symm) hc1.wf hc1.rep hℓ (fld := 2) (by decide) hv2
  obtain ⟨hp3, hw3, hc3, hs3, hd3⟩ := canonical_pathField_write hU
    (hfr.trans_eq (hc2.frontier_eq.trans hc1.frontier_eq).symm) hc2.wf hc2.rep hℓ
    (fld := 3) (by decide) hv3
  refine ⟨⟨hp1, workPathFieldPre_with_mem hp2 s.mem, workPathFieldPre_with_mem hp3 s.mem⟩, ?_⟩
  refine hw1.call_eq (c₂ := 8) subset_rfl (hw2.call_eq (c₂ := 4) subset_rfl ?_)
  framed_triple_step
  exact ⟨(hc1.trans hc2).trans hc3, (hd3 ℓ 1 (by decide) (Or.inr (by decide))).trans
      ((hd2 ℓ 1 (by decide) (Or.inr (by decide))).trans hs1),
    (hd3 ℓ 2 (by decide) (Or.inr (by decide))).trans hs2, hs3, fun j f hf hne =>
      (hd3 j f hf (by omega)).trans ((hd2 j f hf (by omega)).trans (hd1 j f hf (by omega)))⟩

private theorem delUpReadRow_spec {ℓ : ℕ} {s : Memory.State} (hU : U ≤ 2 ^ w)
    (hfr : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s.frontier)
    (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    let ns := nodeSubEnvOf (canonicalTreeLayout h w base)
    DelUpReadRowPre w (ns, ℓ) s ∧
    Memory.FramedTriple w s (delUpReadRowGenProg (ns, ℓ)) 10 ∅ fun r t =>
      r = ⟨wpRead h w base (ℓ - 1) 0 s.mem, wpRead h w base ℓ 0 s.mem,
        wpRead h w base ℓ 1 s.mem, wpRead h w base ℓ 2 s.mem, wpRead h w base ℓ 3 s.mem⟩ ∧
      t = s := by
  obtain ⟨hpp, hfp⟩ :=
    readWorkPathField_spec hU hfr ((Nat.sub_le ℓ 1).trans hℓ) (fld := 0) (by decide)
  obtain ⟨_, hf0⟩ := readWorkPathField_spec hU hfr hℓ (fld := 0) (by decide)
  obtain ⟨_, hf1⟩ := readWorkPathField_spec hU hfr hℓ (fld := 1) (by decide)
  obtain ⟨_, hf2⟩ := readWorkPathField_spec hU hfr hℓ (fld := 2) (by decide)
  obtain ⟨_, hf3⟩ := readWorkPathField_spec hU hfr hℓ (fld := 3) (by decide)
  refine ⟨⟨h1, hpp, fun _ hf => (readWorkPathField_spec hU hfr hℓ hf).1⟩,
    hfp.call_eq (c₂ := 8) subset_rfl (hf0.call_eq (c₂ := 6) subset_rfl
      (hf1.call_eq (c₂ := 4) subset_rfl (hf2.call_eq (c₂ := 2) subset_rfl
        (hf3.call_eq (c₂ := 0) subset_rfl ?_))))⟩
  framed_triple_step
  exact ⟨rfl, rfl⟩

/-! ## Section 3: Loop Steps and Canonical Specifications -/

private structure RecordPathAt (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base padCard : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st : (canonicalSchedule h).TreeState) (z : Fin (canonicalSchedule h).paddedUniv)
    (s₀ : Memory.State) (ℓ : ℕ) (a : RecordPathState) (t : Memory.State) : Prop where
  one_le : 1 ≤ ℓ
  le_depth : ℓ ≤ (canonicalSchedule h).depth
  post : CanonicalCoordPost h w base padCard scheme st s₀
    ⟨ℓ, coordWordAt st z ℓ one_le le_depth⟩ a t
  path : InsPathOk h w base st.seeds z ℓ t.mem

private theorem recordKeyPathStep_spec {k : ℕ} {z : Fin (canonicalSchedule h).paddedUniv}
    {s₀ sm : Memory.State} {a : RecordPathState}
    (hU : U ≤ 2 ^ w) (hfr0 : base + totalSpaceWords h w ≤ s₀.frontier)
    (hk : k + 1 < (canonicalSchedule h).depth)
    (hinv : RecordPathAt h w base padCard scheme st z s₀ (k + 1) a sm) :
    let tl := canonicalTreeLayout h w base
    RecordKeyPathStepPre w (subQueryEnvOf tl, a) sm ∧
    Memory.FramedTriple w sm (recordKeyPathStepGenProg (subQueryEnvOf tl, a))
      (maxEdgeCost (canonicalSchedule h) + 104) (queryModSet h w base)
      (RecordPathAt h w base padCard scheme st z s₀ (k + 2)) := by
  obtain ⟨_, _, ⟨rfl, hft, hwf, hrep, hpt⟩, hpath⟩ := hinv
  have h1 : 1 ≤ k + 1 := Nat.succ_pos k
  have hfrm := hfr0.trans_eq hft.symm
  obtain ⟨hsp, hsft, hfr1⟩ := canonical_step_fwd hU hfrm hwf hrep h1 hk z
  obtain ⟨_, _, hsmod, hsr, hsfr, hswf, hsrep, hspot⟩ := framedTriple_iff_realization.mp hsft
  obtain ⟨hwp, hwft⟩ := insWritePathPair_spec hU hfr1 hswf hsrep z (Nat.succ_pos (k + 1)) hk
    (hpath.of_scratch_modifies hU hfrm hsmod)
  have he := edgeCost_le_maxEdgeCost (canonicalSchedule h) hk
  refine ⟨?_, Memory.FramedTriple.mono (c := 96 +
      (routerRoundCostBound (canonicalSchedule h) (k + 1) (canonicalSchedule h).cap +
        idCompressorCostBound (canonicalSchedule h) (k + 1 + 1) (canonicalSchedule h).cap) + 8)
      ?_ (by omega) (fun _ _ hq => hq)⟩
  · dsimp only [RecordKeyPathStepPre, coordWordAt]
    rw [hsr]
    exact ⟨hsp, hwp⟩
  · refine hsft.seq (c₂ := 8) Set.subset_union_left ?_
    rw [hsr]
    refine hwft.call (c₂ := 0) Set.subset_union_right fun _ t ⟨hwp', hpath'⟩ _ => ?_
    framed_triple_step
    exact ⟨Nat.succ_pos (k + 1), hk, ⟨rfl, (hwp'.frontier_eq.trans hsfr).trans hft, hwp'.wf,
      hwp'.rep, (hwp'.pot_eq.trans hspot).trans hpt⟩, hpath'⟩

private structure DelDownAt (h : ValidRegime U V n R p_min q_min p_max q_max) (w base padCard : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st : (canonicalSchedule h).TreeState) (x : Fin (canonicalSchedule h).paddedUniv)
    (ch : ℕ → Fin (canonicalSchedule h).paddedUniv) (m₀ : ℕ)
    (hm₀ : m₀ ≤ (canonicalSchedule h).depth) (s₀ : Memory.State)
    (ℓ : ℕ) (a : DelDownState) (t : Memory.State) : Prop where
  one_le : 1 ≤ ℓ
  le_top : ℓ ≤ m₀
  post : CanonicalCoordPost h w base padCard scheme st s₀
    ⟨ℓ, (st.seeds.idAt ℓ one_le (le_top.trans hm₀) (ch ℓ)).val⟩ a t
  stack : DelStackOk h w base st x ch ℓ m₀ hm₀ s₀.mem t.mem

private theorem delDown_write_step {m₀ p : ℕ} {x : Fin (canonicalSchedule h).paddedUniv}
    {ch : ℕ → Fin (canonicalSchedule h).paddedUniv} {hm₀ : m₀ ≤ (canonicalSchedule h).depth}
    {s₀ sm : Memory.State} {e r : DelDownState} (hU : U ≤ 2 ^ w)
    (hfr_st : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ sm.frontier)
    (h1 : 1 ≤ p) (hp : p + 1 ≤ m₀) (hpost : CanonicalCoordPost h w base padCard scheme st s₀ e r sm)
    (hsk : DelStackOk h w base st x ch (p + 1) m₀ hm₀ s₀.mem sm.mem) :
    let hpd := hp.trans hm₀
    let ns := nodeSubEnvOf (canonicalTreeLayout h w base)
    let idz := st.seeds.idAt (p + 1) (Nat.succ_pos p) hpd (ch (p + 1))
    let idp := st.seeds.idAt p h1 (Nat.le_of_succ_le hpd) (ch p)
    (∀ mode prev, WriteWorkPathTriplePre w ⟨ns, p + 1, idz.val, mode, prev⟩ sm) ∧
    Memory.FramedTriple w sm (writeWorkPathTripleGenProg ⟨ns, p + 1, idz.val,
        delModeOf ((delWaitAt st x p h1 hpd).lookup idz), idp.val⟩ >>=
        fun _ => pure (⟨p, idp.val⟩ : DelDownState))
      12 (preForestSet h w base) (DelDownAt h w base padCard scheme st x ch m₀ hm₀ s₀ p) := by
  intro hpd ns idz idp
  have hm_lt : delModeOf ((delWaitAt st x p h1 hpd).lookup idz) <
      2 ^ descFieldBits (canonicalSchedule h) :=
    Nat.lt_of_lt_of_le (match (delWaitAt st x p h1 hpd).lookup idz with
        | none => Nat.one_lt_two | some _ => Nat.two_pos)
      (le_of_eq_of_le (pow_one 2).symm
        (Nat.pow_le_pow_right Nat.two_pos (canonical_descFieldBits_bounds h hU).1))
  obtain ⟨⟨hf1, hf2, hf3⟩, hwt_ft⟩ := writeWorkPathTriple_spec hU hfr_st hpost.wf hpost.rep hpd
    (idz.isLt.trans_le (Nat.pow_le_pow_right Nat.two_pos
      (canonical_idBits_le_descFieldBits h (Nat.succ_pos p) hpd).2)) hm_lt
    (idp.isLt.trans_le (Nat.pow_le_pow_right Nat.two_pos
      (canonical_idBits_le_descFieldBits h h1 (Nat.le_of_succ_le hpd)).2))
  refine ⟨fun _ _ => ⟨hf1, hf2, hf3⟩, hwt_ft.call (c₂ := 0) subset_rfl
    fun _ t ⟨hcp, r1, r2, r3, hoth⟩ _ => Memory.FramedTriple.pure ⟨h1, Nat.le_of_succ_le hp,
      hpost.trans ⟨rfl, hcp.frontier_eq, hcp.wf, hcp.rep, hcp.pot_eq⟩,
      fun j f hj hf hc => (hoth j f hf (by omega)).trans (hsk.1 j f hj hf hc),
      fun q hq1 hqp hqm => ?_⟩⟩
  rcases Nat.eq_or_lt_of_le hqp with rfl | hlt
  · exact ⟨r1, r2, r3⟩
  · obtain ⟨s1, s2, s3⟩ := hsk.2 q hq1 hlt hqm
    have hne : p + 1 ≠ q + 1 := (Nat.succ_lt_succ hlt).ne
    exact ⟨(hoth _ 1 (by decide) (Or.inl hne)).trans s1,
      (hoth _ 2 (by decide) (Or.inl hne)).trans s2, (hoth _ 3 (by decide) (Or.inl hne)).trans s3⟩

private theorem delDownStep_of_branch {m₀ p : ℕ} {x : Fin (canonicalSchedule h).paddedUniv}
    {ch : ℕ → Fin (canonicalSchedule h).paddedUniv} {hm₀ : m₀ ≤ (canonicalSchedule h).depth}
    {s₀ sm : Memory.State} {a : DelDownState} (hU : U ≤ 2 ^ w)
    (hfr0 : base + totalSpaceWords h w ≤ s₀.frontier) (h1 : 1 ≤ p) (hp : p + 1 ≤ m₀)
    (hnode : wpRead h w base (p + 1) 0 s₀.mem = (st.seeds.nodeAt (p + 1) (hp.trans hm₀) x).val)
    (hinv : DelDownAt h w base padCard scheme st x ch m₀ hm₀ s₀ (p + 1) a sm)
    {lk : Option (Fin (2 ^ (canonicalSchedule h).idBits p))}
    (hlk : (delWaitAt st x p h1 (hp.trans hm₀)).lookup
      (st.seeds.idAt (p + 1) (Nat.succ_pos p) (hp.trans hm₀) (ch (p + 1))) = lk)
    (hbr :
      let hpd := hp.trans hm₀
      let tl := canonicalTreeLayout h w base
      let ns := nodeSubEnvOf tl
      let idz := st.seeds.idAt (p + 1) (Nat.succ_pos p) hpd (ch (p + 1))
      let idp := st.seeds.idAt p h1 (Nat.le_of_succ_le hpd) (ch p)
      let we := nodeWaitEnv (canonicalSchedule h) w tl.mm.streamBase (p + 1)
        (st.seeds.nodeAt (p + 1) hpd x).val
      we.waitBitOff + waitSliceBits we < forestBitOffOf (canonicalSchedule h) →
      waitValsOff we < forestBitOffOf (canonicalSchedule h) →
      Fits w (forestBitOffOf (canonicalSchedule h)) →
      tl.mm.streamBase + packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ sm.frontier →
      WaitingListRep we (delWaitAt st x p h1 hpd) sm.mem →
      Memory.FramedTriple w sm (writeWorkPathTripleGenProg ⟨ns, p + 1, idz.val, delModeOf lk,
          idp.val⟩ >>= fun _ => pure (⟨p, idp.val⟩ : DelDownState))
        12 (preForestSet h w base) (DelDownAt h w base padCard scheme st x ch m₀ hm₀ s₀ p) →
      ((delLkVal lk).1 ≠ 1 → WaitPopPre w we sm) ∧
      Memory.FramedTriple w sm (delDownTailProg ns we (p + 1) idz.val (delLkVal lk))
        14 (preForestSet h w base) (DelDownAt h w base padCard scheme st x ch m₀ hm₀ s₀ p)) :
    DelDownStepPre w (nodeSubEnvOf (canonicalTreeLayout h w base), a) sm ∧
    Memory.FramedTriple w sm (delDownStepGenProg (nodeSubEnvOf (canonicalTreeLayout h w base), a))
      166 (preForestSet h w base) (DelDownAt h w base padCard scheme st x ch m₀ hm₀ s₀ p) := by
  obtain ⟨_, _, hpost, hsk⟩ := hinv
  have ha := hpost.result_eq
  subst a
  have hpd := hp.trans hm₀
  have h2 : 2 ≤ p + 1 := Nat.succ_le_succ h1
  let u := st.seeds.nodeAt (p + 1) hpd x
  let idz := st.seeds.idAt (p + 1) (Nat.succ_pos p) hpd (ch (p + 1))
  let we := nodeWaitEnv (canonicalSchedule h) w (canonicalTreeLayout h w base).mm.streamBase
    (p + 1) u.val
  have hrdy := canonical_seedEvalReady_forest h hU (hfr0.trans_eq hpost.frontier_eq.symm)
    hpost.rep.clmulRep
  have hu_eq := (hsk.1 (p + 1) 0 hpd (by decide) (Or.inl rfl)).trans hnode
  obtain ⟨hrp, hrft⟩ := readWorkPathField_spec hU hrdy.hfr_st hpd (fld := 0) (by decide)
  obtain ⟨_, _, _, hrr0, _⟩ := framedTriple_iff_realization.mp hrft
  obtain ⟨hbp, hbft, hbb⟩ := buildNodeWaitEnv_raw_spec hU hrdy.hfr_st hpost.rep.descRep h2 hpd u
  obtain ⟨_, _, _, hbres, _⟩ := framedTriple_iff_realization.mp hbft
  have hbd : we.waitBitOff + waitSliceBits we < forestBitOffOf (canonicalSchedule h) :=
    (hbb.trans_le (Nat.le_add_right _ _)).trans (canonical_workTmpHdr_bounds h).1
  have hvbd : waitValsOff we < forestBitOffOf (canonicalSchedule h) := lt_of_le_of_lt (by
    dsimp only [waitValsOff, waitSliceBits]
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    exact Nat.le_add_right _ _) hbd
  have hwr : WaitingListRep we (delWaitAt st x p h1 hpd) sm.mem :=
    hpost.rep.waitRep (p + 1) h2 hpd u
  have hwl_ft : Memory.FramedTriple w sm (waitLookupGenProg (we, idz.val)) 6 ∅
      (fun out t => out = delLkVal lk ∧ t = sm) :=
    (waitLookup_framedTriple (w := w) rfl hwr hbd hrdy.hfr_st idz).mono le_rfl
      fun _ _ ⟨ht, ho⟩ => ⟨by
        dsimp only [we, nodeWaitEnv, idz] at ho
        rw [hlk] at ho
        cases lk <;> exact ho, ht⟩
  obtain ⟨_, _, _, hlr, hls⟩ := framedTriple_iff_realization.mp hwl_ft
  dsimp only [we, u, idz] at hbres hls hlr
  obtain ⟨hwtp, hwft⟩ := delDown_write_step hU hrdy.hfr_st h1 hp hpost hsk
  rw [hlk] at hwft
  obtain ⟨hpk_pre, htail⟩ := hbr hbd hvbd hrdy.hfit_tb hrdy.hfr_st hwr hwft
  have hwp_eq : waitParamsOfSub (nodeSubEnvOf (canonicalTreeLayout h w base)) =
      waitParamsOf (canonicalTreeLayout h w base) := rfl
  refine ⟨?_, ?_⟩
  · dsimp only [DelDownStepPre]
    rw [hrr0.trans hu_eq, hwp_eq, hbres, hlr, hls]
    exact ⟨Nat.succ_pos p, hrp, hbp,
      ⟨forestBitOffOf _, _, rfl, idz.isLt, hwr, hbd, hrdy.hfit_tb, hrdy.hfr_st⟩, hwtp, hpk_pre⟩
  · dsimp only [delDownStepGenProg]
    rw [show (166 : ℕ) = 2 + 164 from rfl]
    framed_triple_step
    dsimp only [wpRead] at hu_eq
    rw [hu_eq]
    exact hbft.call_eq (c₂ := 20) (Set.empty_subset _)
      (hwl_ft.call_eq (c₂ := 14) (Set.empty_subset _) htail)

private theorem delDownStep_spec {m₀ p : ℕ} {x : Fin (canonicalSchedule h).paddedUniv}
    {ch : ℕ → Fin (canonicalSchedule h).paddedUniv} {hm₀ : m₀ ≤ (canonicalSchedule h).depth}
    {s₀ sm : Memory.State} {a : DelDownState} (hU : U ≤ 2 ^ w)
    (hfr0 : base + totalSpaceWords h w ≤ s₀.frontier)
    (hch : IsDelChain st d storeLvl x m₀ hm₀ x ch)
    (hnodes : DelNodes h w base st.seeds x m₀ hm₀ s₀.mem) (h1 : 1 ≤ p) (hp : p + 1 ≤ m₀)
    (hinv : DelDownAt h w base padCard scheme st x ch m₀ hm₀ s₀ (p + 1) a sm) :
    DelDownStepPre w (nodeSubEnvOf (canonicalTreeLayout h w base), a) sm ∧
    Memory.FramedTriple w sm (delDownStepGenProg (nodeSubEnvOf (canonicalTreeLayout h w base), a))
      166 (preForestSet h w base) (DelDownAt h w base padCard scheme st x ch m₀ hm₀ s₀ p) := by
  rcases hlk : (delWaitAt st x p h1 (hp.trans hm₀)).lookup
      (st.seeds.idAt (p + 1) (Nat.succ_pos p) (hp.trans hm₀) (ch (p + 1))) with _ | pv
  · obtain ⟨hne, hyp⟩ := (hch.step p h1 hp).2 hlk
    refine delDownStep_of_branch hU hfr0 h1 hp (hnodes _ (Nat.succ_pos p) hp) hinv hlk
      fun hbd hvbd hfit hfr_st hwr hwft => ⟨fun _ => ⟨_, _, rfl, hne, hwr, hbd, hfit, hfr_st⟩, ?_⟩
    rw [delDownTailProg, delLkVal, ite_eq_right Nat.zero_ne_one]
    refine (waitPeekPrev_framedTriple rfl hwr hvbd hfr_st hne).call (c₂ := 12)
      (Set.empty_subset _) fun o t hpk _ => ?_
    obtain ⟨ho, ht⟩ : o = ((delWaitAt st x p h1 (hp.trans hm₀)).popEntry hne).2.val ∧ t = sm := hpk
    rwa [ho, ht, hyp]
  · refine delDownStep_of_branch hU hfr0 h1 hp (hnodes _ (Nat.succ_pos p) hp) hinv hlk
      fun _ _ _ _ _ hwft => ⟨fun hne => (hne rfl).elim, ?_⟩
    rw [delDownTailProg, delLkVal, ite_eq_left rfl, (hch.step p h1 hp).1 pv hlk]
    exact hwft.mono (by decide) fun _ _ hq => hq

private structure DelUpAt (h : ValidRegime U V n R p_min q_min p_max q_max) (w base padCard : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st : (canonicalSchedule h).TreeState) (x : Fin (canonicalSchedule h).paddedUniv)
    (ch : ℕ → Fin (canonicalSchedule h).paddedUniv) (m₀ : ℕ)
    (hm₀ : m₀ ≤ (canonicalSchedule h).depth) (s₀ s₂ : Memory.State)
    (ℓ : ℕ) (a : DelUpState) (t : Memory.State) : Prop where
  one_le : 1 ≤ ℓ
  le_top : ℓ ≤ m₀
  post :
    let hℓd := le_top.trans hm₀
    let res := st.deleteAndGetQuotient scheme ℓ one_le hℓd
      (st.seeds.nodeAt ℓ hℓd x) (st.seeds.idAt ℓ one_le hℓd (ch ℓ))
    CanonicalCoordPost h w base padCard scheme res.1 s₂
      ⟨ℓ + 1, (deleteQuot res).val, (deleteVal res).val⟩ a t
  stack : DelStackOk h w base st x ch 1 m₀ hm₀ s₀.mem t.mem

private theorem DelUpAt.of_eq {m₀ ℓ : ℕ} {st' : (canonicalSchedule h).TreeState}
    {x : Fin (canonicalSchedule h).paddedUniv} {ch : ℕ → Fin (canonicalSchedule h).paddedUniv}
    {hm₀ : m₀ ≤ (canonicalSchedule h).depth} {s₀ s₂ t : Memory.State} {a : DelUpState}
    {q : Fin ((canonicalSchedule h).quotUniv ℓ)} {v : Fin (canonicalSchedule h).valBound}
    (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ m₀)
    (hpost : CanonicalCoordPost h w base padCard scheme st' s₂ ⟨ℓ + 1, q.val, v.val⟩ a t)
    (hres : st.deleteAndGetQuotient scheme ℓ h1 (hℓ.trans hm₀)
      (st.seeds.nodeAt ℓ (hℓ.trans hm₀) x)
      (st.seeds.idAt ℓ h1 (hℓ.trans hm₀) (ch ℓ)) = (st', q, v))
    (hsk : DelStackOk h w base st x ch 1 m₀ hm₀ s₀.mem t.mem) :
    DelUpAt h w base padCard scheme st x ch m₀ hm₀ s₀ s₂ ℓ a t := by
  refine ⟨h1, hℓ, ?_, hsk⟩
  dsimp only
  rwa [hres]

private theorem delUp_tail_finish {m₀ k c : ℕ} {x : Fin (canonicalSchedule h).paddedUniv}
    {ch : ℕ → Fin (canonicalSchedule h).paddedUniv} {hm₀ : m₀ ≤ (canonicalSchedule h).depth}
    {s₀ s₂ sq : Memory.State} {st₀ st' : (canonicalSchedule h).TreeState} {α : Type} {e r : α}
    {S : Set ℕ} {p : Memory.Prog Unit}
    {q : Fin ((canonicalSchedule h).quotUniv (k + 2))} {v : Fin (canonicalSchedule h).valBound}
    (hk : k + 2 ≤ m₀) (hS : S ⊆ delModSet h w base)
    (hps : CanonicalCoordPost h w base padCard scheme st₀ s₂ e r sq)
    (hsk : DelStackOk h w base st x ch 1 m₀ hm₀ s₀.mem sq.mem)
    (hft : Memory.FramedTriple w sq p c S fun _ t =>
      CanonicalCoordPost h w base padCard scheme st' sq () () t ∧
      WorkPathSliceEq h w base sq.mem t.mem)
    (hres : st.deleteAndGetQuotient scheme (k + 2) (Nat.succ_pos (k + 1)) (hk.trans hm₀)
      (st.seeds.nodeAt (k + 2) (hk.trans hm₀) x)
      (st.seeds.idAt (k + 2) (Nat.succ_pos (k + 1)) (hk.trans hm₀) (ch (k + 2))) = (st', q, v)) :
    Memory.FramedTriple w sq (p >>= fun _ => pure (⟨k + 2 + 1, q.val, v.val⟩ : DelUpState))
      c (delModSet h w base) (DelUpAt h w base padCard scheme st x ch m₀ hm₀ s₀ s₂ (k + 2)) :=
  hft.call (c₂ := 0) hS fun _ _ ⟨hcp, hfrm⟩ _ =>
    Memory.FramedTriple.pure (DelUpAt.of_eq (Nat.succ_pos _) hk
      (hps.trans ⟨rfl, hcp.frontier_eq, hcp.wf, hcp.rep, hcp.pot_eq⟩) hres (hsk.of_frame hfrm))

private theorem delUpStep_of_branch {m₀ k : ℕ} {x : Fin (canonicalSchedule h).paddedUniv}
    {ch : ℕ → Fin (canonicalSchedule h).paddedUniv} {hm₀ : m₀ ≤ (canonicalSchedule h).depth}
    {s₀ s₂ sm : Memory.State} {a : DelUpState} (hU : U ≤ 2 ^ w)
    (hfr2 : base + totalSpaceWords h w ≤ s₂.frontier)
    (hwfp : st.WellFormedPadded scheme d storeLvl) (hch : IsDelChain st d storeLvl x m₀ hm₀ x ch)
    (hloads : DelLoads st.seeds d x m₀ hm₀) (hnodes : DelNodes h w base st.seeds x m₀ hm₀ s₀.mem)
    (hk : k + 2 ≤ m₀) (hinv : DelUpAt h w base padCard scheme st x ch m₀ hm₀ s₀ s₂ (k + 1) a sm)
    {lk : Option (Fin (2 ^ (canonicalSchedule h).idBits (k + 1)))}
    (hlk : (delWaitAt st x (k + 1) (Nat.succ_pos k) (hk.trans hm₀)).lookup
      (st.seeds.idAt (k + 2) (Nat.succ_pos (k + 1)) (hk.trans hm₀) (ch (k + 2))) = lk)
    (hbr :
      let uP := st.seeds.nodeAt (k + 1) (Nat.le_of_succ_le (hk.trans hm₀)) x
      let uC := st.seeds.nodeAt (k + 2) (hk.trans hm₀) x
      let idZ := st.seeds.idAt (k + 2) (Nat.succ_pos (k + 1)) (hk.trans hm₀) (ch (k + 2))
      let idP := st.seeds.idAt (k + 1) (Nat.succ_pos k) (Nat.le_of_succ_le (hk.trans hm₀))
        (ch (k + 1))
      let res := st.deleteAndGetQuotient scheme (k + 1) (Nat.succ_pos k)
        (Nat.le_of_succ_le (hk.trans hm₀)) uP idP
      let qN := (st.seeds.stepCoordEquiv (Nat.succ_pos k) (hk.trans hm₀)
        ⟨uP, idP, deleteQuot res⟩).quot
      let tl := canonicalTreeLayout h w base
      let ns := nodeSubEnvOf tl
      let qa : NodeKeySubArgs := ⟨ns, k + 2, uC.val, idZ.val⟩
      ∀ (sl' : Fin (canonicalSchedule h).paddedUniv → ℕ) (ss : Memory.State),
        DeletePrefixPost scheme st res.1 d storeLvl sl' (k + 1)
          (Nat.le_of_succ_le (hk.trans hm₀)) (ch (k + 1)) →
        base + totalSpaceWords h w ≤ ss.frontier →
        CanonicalCoordPost h w base padCard scheme res.1 s₂ () () ss →
        DelStackOk h w base st x ch 1 m₀ hm₀ s₀.mem ss.mem →
        ∃ cBr, (cBr ≤ 54 + if hlt : k + 2 < (canonicalSchedule h).depth then 280 else
            112 * DynamicMatching.rounds scheme (res.1.leaves (Nat.le_antisymm (hk.trans hm₀)
              (Nat.not_lt.mp hlt) ▸ uC)).dom + 388) ∧
          (delModeOf lk = 0 → NodeRemoveWaitSubPre w qa ss) ∧
          (delModeOf lk ≠ 0 → NodeQuerySubPre w qa ss ∧ NodeReplaceSubPre w
            ⟨ns, tl.mmRep, k + 2, uC.val, idZ.val, qN.val, (deleteVal res).val⟩
            ((Memory.spec 0).clientState ss (nodeQuerySubGenProg qa))) ∧
          Memory.FramedTriple w ss (delUpTailProg ns tl.mmRep (k + 2) uC.val idZ.val
              (delModeOf lk) qN.val (deleteVal res).val) cBr (delModSet h w base)
            (DelUpAt h w base padCard scheme st x ch m₀ hm₀ s₀ s₂ (k + 2))) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let ex := 112 * DynamicMatching.rounds scheme
      (st.leaves (st.seeds.nodeAt P.depth le_rfl x)).dom + 108
    DelUpStepPre w (⟨subQueryEnvOf tl, tl.mmRep⟩, a) sm ∧
    ∃ c', c' + delUpPot P m₀ ex (k + 1) ≤ delUpPot P m₀ ex k + (maxEdgeCost P + 440) ∧
      Memory.FramedTriple w sm (delUpStepGenProg (⟨subQueryEnvOf tl, tl.mmRep⟩, a)) c'
        (delModSet h w base) (DelUpAt h w base padCard scheme st x ch m₀ hm₀ s₀ s₂ (k + 2)) := by
  obtain ⟨_, _, hpost, hsk⟩ := hinv
  have h1 : 1 ≤ k + 1 := Nat.succ_pos k
  have hpd : k + 2 ≤ (canonicalSchedule h).depth := hk.trans hm₀
  have hlt : k + 1 < (canonicalSchedule h).depth := hpd
  let uP := st.seeds.nodeAt (k + 1) hlt.le x
  let uC := st.seeds.nodeAt (k + 2) hpd x
  let idZ := st.seeds.idAt (k + 2) (Nat.succ_pos (k + 1)) hpd (ch (k + 2))
  let idP := st.seeds.idAt (k + 1) h1 hlt.le (ch (k + 1))
  let res := st.deleteAndGetQuotient scheme (k + 1) h1 hlt.le uP idP
  have ha : a = ⟨k + 2, (deleteQuot res).val, (deleteVal res).val⟩ := hpost.result_eq
  subst a
  let cm : (canonicalSchedule h).LevelCoord (k + 1) := ⟨uP, idP, deleteQuot res⟩
  have hat := hch.at_lvl (k + 1) h1 (Nat.le_of_succ_le hk)
  obtain ⟨vp, hdp⟩ := Option.isSome_iff_exists.mp
    (((canonicalSchedule h).mem_paddedDom_iff d (ch (k + 1))).mp hat.mem)
  obtain ⟨_, _, sl', hpp⟩ := deleteAndGetQuotient_spec hwfp (k + 1) h1 hlt.le uP (ch (k + 1))
    vp hdp hat.node_eq hat.sl_le fun j hj2 hj =>
      (st.seeds.ancestorAt_nodeAt hj hlt.le x).symm ▸ hloads j hj2 (hj.trans (Nat.le_of_succ_le hk))
  have ⟨_, _, hlv⟩ := st.deleteAndGetQuotient_untouched scheme (k + 1) h1 hlt.le uP idP
  have hfrm := hfr2.trans_eq hpost.frontier_eq.symm
  have hrdy := canonical_seedEvalReady_forest h hU hfrm hpost.rep.clmulRep
  obtain ⟨hrp, hrft⟩ := delUpReadRow_spec hU hrdy.hfr_st (Nat.succ_pos (k + 1)) hpd
  obtain ⟨r1, r2, r3⟩ := hsk.2 (k + 1) h1 h1 hk
  have hup := (hsk.1 (k + 1) 0 hlt.le (by decide) (Or.inl rfl)).trans
    (hnodes _ h1 (Nat.le_of_succ_le hk))
  have huc := (hsk.1 (k + 2) 0 hpd (by decide) (Or.inl rfl)).trans (hnodes _ (Nat.succ_pos _) hk)
  have hrow : (⟨wpRead h w base (k + 2 - 1) 0 sm.mem, wpRead h w base (k + 2) 0 sm.mem,
      wpRead h w base (k + 2) 1 sm.mem, wpRead h w base (k + 2) 2 sm.mem,
      wpRead h w base (k + 2) 3 sm.mem⟩ : DelUpRow) =
        ⟨uP.val, uC.val, idZ.val, delModeOf lk, idP.val⟩ := by
    rw [show k + 2 - 1 = k + 1 from rfl, hup, huc, r1, r2, r3, hlk]
  obtain ⟨_, _, _, hrr0, hrs⟩ := framedTriple_iff_realization.mp hrft
  obtain ⟨hsp, hsft⟩ := stepGlobalCoordFwd_spec hU hfrm hpost.wf hpost.rep h1 hlt cm
  obtain ⟨_, _, hsmod, hsr, hsfr, hswf, hsrep, hspot⟩ := framedTriple_iff_realization.mp hsft
  rw [congrArg (fun g => g.stepCoordEquiv h1 hlt cm) hpp.seeds_eq] at hsr
  dsimp only [cm] at hsr
  obtain ⟨cBr, hcBr, hrem, hrep_p, htail⟩ := hbr sl' _ hpp (hfrm.trans_eq hsfr.symm)
    (hpost.trans ⟨rfl, hsfr, hswf, hsrep, hspot⟩)
    (hsk.of_frame fun _ _ _ hhi => readBitsAt_of_scratch_modifies hU hfrm hsmod hhi)
  have hde : (subQueryEnvOf (canonicalTreeLayout h w base)).descEnv =
      descEnvOf (canonicalTreeLayout h w base) := rfl
  have hns : (subQueryEnvOf (canonicalTreeLayout h w base)).ns =
      nodeSubEnvOf (canonicalTreeLayout h w base) := rfl
  refine ⟨?_, _, delUpPot_step hk hm₀ (hlv hlt) hcBr, ?_⟩
  · dsimp only [DelUpStepPre]
    rw [hde, hns, hrr0.trans hrow, hrs, show k + 2 - 1 = k + 1 from rfl, hsr]
    exact ⟨hrp, hsp, hrem, hrep_p⟩
  · refine hrft.call_eq (Set.empty_subset _) ?_
    rw [hrow]
    refine hsft.seq (c₂ := cBr) Set.subset_union_left ?_
    rwa [hsr]

private theorem delUpStep_spec {m₀ k : ℕ} {x : Fin (canonicalSchedule h).paddedUniv}
    {ch : ℕ → Fin (canonicalSchedule h).paddedUniv} {hm₀ : m₀ ≤ (canonicalSchedule h).depth}
    {s₀ s₂ sm : Memory.State} {a : DelUpState} (hU : U ≤ 2 ^ w) (hV : V < 2 ^ w)
    (hfr2 : base + totalSpaceWords h w ≤ s₂.frontier)
    (hwfp : st.WellFormedPadded scheme d storeLvl) (hch : IsDelChain st d storeLvl x m₀ hm₀ x ch)
    (hloads : DelLoads st.seeds d x m₀ hm₀) (hnodes : DelNodes h w base st.seeds x m₀ hm₀ s₀.mem)
    (hk : k + 2 ≤ m₀) (hinv : DelUpAt h w base padCard scheme st x ch m₀ hm₀ s₀ s₂ (k + 1) a sm) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let ex := 112 * DynamicMatching.rounds scheme
      (st.leaves (st.seeds.nodeAt P.depth le_rfl x)).dom + 108
    DelUpStepPre w (⟨subQueryEnvOf tl, tl.mmRep⟩, a) sm ∧
    ∃ c', c' + delUpPot P m₀ ex (k + 1) ≤ delUpPot P m₀ ex k + (maxEdgeCost P + 440) ∧
      Memory.FramedTriple w sm (delUpStepGenProg (⟨subQueryEnvOf tl, tl.mmRep⟩, a)) c'
        (delModSet h w base) (DelUpAt h w base padCard scheme st x ch m₀ hm₀ s₀ s₂ (k + 2)) := by
  have ⟨h2, hpd⟩ : 2 ≤ k + 2 ∧ k + 2 ≤ _ := ⟨Nat.le_add_left 2 k, hk.trans hm₀⟩
  rcases hlk : (delWaitAt st x (k + 1) (Nat.succ_pos k) hpd).lookup
      (st.seeds.idAt (k + 2) (Nat.succ_pos (k + 1)) hpd (ch (k + 2))) with _ | pv
  · refine delUpStep_of_branch hU hfr2 hwfp hch hloads hnodes hk hinv hlk ?_
    intro _ uC idZ idP res qN _ _ _ _ ss hpp hfrs hps hsks
    obtain ⟨vz, hne, yC, yP, wt', _, hq, hold, hpop, hnew, _, _, hres⟩ :=
      nodeWait_miss_spec hwfp hpd (hch.at_lvl _ (Nat.succ_pos _) hk) (hloads _ h2 hk) hlk
    obtain ⟨_, hyp0⟩ := (hch.step (k + 1) (Nat.succ_pos k) hk).2 hlk
    have hyp : yP = idP := by rwa [WaitingList.popEntry, hpop] at hyp0
    rw [hyp] at hpop hres
    have hdeq := hpp.above_dom_eq (k + 2) (Nat.one_le_of_lt h2) hpd (Nat.lt_succ_self _) uC
    obtain ⟨hne', hpop'⟩ : ∃ hne', (res.1.nodeWait (k + 2) h2 hpd uC).pop hne' =
        ((yC, idP), wt') := (hpp.above_wait_eq _ h2 hpd (Nat.lt_succ_self _) uC).symm ▸ ⟨hne, hpop⟩
    obtain ⟨hqp, qf⟩ := nodeQuerySub_spec hU hV hfrs hps.wf hps.rep h2 hpd uC idZ
    obtain ⟨_, _, _, q⟩ := framedTriple_iff_realization.mp qf
    obtain ⟨rp, rf⟩ := nodeReplaceSub_spec hU hV (hfrs.trans_eq q.frontier_eq.symm) q.wf q.rep
      h2 hpd uC hne' hpop' idZ (hdeq.symm ▸ hold) (hdeq.symm ▸ hnew) qN (deleteVal res)
    rw [delUpTailProg, delModeOf, ite_eq_right Nat.one_ne_zero]
    refine ⟨_, le_rfl, fun _ => by omega, fun _ => ⟨hqp, rp⟩, qf.seq (preForest_sub_delMod h) ?_⟩
    rw [q.result_eq, hpp.above_query_eq _ (Nat.one_le_of_lt h2) hpd (Nat.lt_succ_self _) uC idZ, hq]
    exact delUp_tail_finish hk Set.subset_union_right (hps.trans q) (hsks.of_frame fun _ _ hlo _ =>
      readBitsAt_nodeQuerySub_of_ge_workPath hU hV hfrs hps.wf hps.rep h2 hpd uC idZ hlo) rf hres
  · refine delUpStep_of_branch hU hfr2 hwfp hch hloads hnodes hk hinv hlk ?_
    intro _ uC idZ _ _ _ _ _ _ _ ss _ hfrs hps hsks
    obtain ⟨_, _, hres⟩ := nodeWait_hit_spec hwfp hpd (hch.at_lvl _ (Nat.succ_pos _) hk) hlk
    rw [(hch.step (k + 1) (Nat.succ_pos k) hk).1 pv hlk] at hres
    obtain ⟨rp, rf⟩ := nodeRemoveWaitSub_spec hU hfrs hps.wf hps.rep h2 hpd uC idZ
    rw [delUpTailProg, delModeOf, ite_eq_left rfl]
    exact ⟨162, by split_ifs <;> omega, fun _ => rp, fun h0 => (h0 rfl).elim, delUp_tail_finish hk
      (preForest_sub_delMod h) hps hsks (rf.mono le_rfl fun _ _ p => ⟨⟨rfl, p.frontier_eq, p.wf,
        p.rep, p.pot_eq⟩, fun _ _ hl _ => p.post_work _ _ ((Nat.le_add_right _ _).trans hl)⟩) hres⟩

end Canon

/-- Canonical `RecordKeyPathPre` and `Memory.FramedTriple` specification for
`recordKeyPathGenProg`: routes `z` (`tag = 0` for `idx < U`, `tag = 1` for `U + idx` with `idx < n`)
across levels `1 .. P.depth`, establishes `PathCheck.InsPathOk` through `P.depth`, and returns
`((nodeAt 1 z).val, (idAt P.depth z).val)` under strict `Fits w U` (no `V` bound,
`WellFormedPadded`, or membership hypothesis), modifying only `Ops.queryModSet h w base`. -/
theorem recordKeyPath_spec {U V n R p_min q_min p_max q_max w base padCard tag idx : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hfitU : Fits w U) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s) (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (z : Fin (canonicalSchedule h).paddedUniv)
    (hz_key : (tag = 0 ∧ idx < U ∧ z.val = idx) ∨ (tag = 1 ∧ idx < n ∧ z.val = U + idx)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
    let arg : RecordKeyPathArgs := ⟨subQueryEnvOf tl, tl.dl.univ, tl.dl.branchBits0, tag, idx⟩
    RecordKeyPathPre w arg s ∧
    Memory.FramedTriple w s (recordKeyPathGenProg arg)
      (P.depth * (maxEdgeCost P + 104)) (queryModSet h w base) fun r t =>
        CanonicalCoordPost h w base padCard scheme st s
          ((st.seeds.nodeAt 1 h1d z).val, (st.seeds.idAt P.depth h1d le_rfl z).val) r t ∧
        InsPathOk h w base st.seeds z P.depth t.mem := by
  intro P tl h1d arg
  obtain ⟨hrp, hrft⟩ := routeKeyToCoordOne_spec hfitU hfr hwf hrep z hz_key
  obtain ⟨_, _, _, hrr, hrfr, hrwf, hr1, hrpot⟩ := framedTriple_iff_realization.mp hrft
  obtain ⟨hwp, hwft⟩ := insWritePathPair_spec hfitU.le (hfr.trans_eq hrfr.symm) hrwf hr1 z le_rfl
    h1d (InsPathOk.zero h st.seeds z _)
  obtain ⟨_, _, _, hwpost, hpath1⟩ := framedTriple_iff_realization.mp hwft
  let c₁ := st.seeds.levelCoordEquiv 1 le_rfl h1d z
  obtain ⟨hls, hlft⟩ := FramedTriple.iterate (body := recordKeyPathStepGenProg)
    (safe := RecordKeyPathStepPre) (d := subQueryEnvOf tl) (n := P.depth - 1)
    (a₀ := ⟨1, ⟨c₁.node.val, c₁.id.val, c₁.quot.val⟩⟩)
    (Q := RecordPathAt h w base padCard scheme st z s P.depth)
    (fun k => RecordPathAt h w base padCard scheme st z s (k + 1))
    ⟨le_rfl, h1d, ⟨rfl, hwpost.frontier_eq.trans hrfr, hwpost.wf, hwpost.rep,
      hwpost.pot_eq.trans hrpot⟩, hpath1⟩
    (fun k hk _ _ hi _ => recordKeyPathStep_spec hfitU.le hfr (show k + 1 < P.depth by omega) hi)
    (fun _ _ hi _ => Nat.sub_add_cancel h1d ▸ hi)
  have hrz : (⟨tl.dl.univ, tl.dl.branchBits0, (subQueryEnvOf tl).descEnv⟩ : RouteZeroEnv) =
      routeZeroEnvOf (canonicalTreeLayout h w base) := rfl
  have he0 := edgeCost_le_maxEdgeCost (canonicalSchedule h) (j := 0) h1d
  have hmul : ((canonicalSchedule h).depth - 1 + 1) * (maxEdgeCost (canonicalSchedule h) + 104) =
      ((canonicalSchedule h).depth - 1) * (maxEdgeCost (canonicalSchedule h) + 104) +
        (maxEdgeCost (canonicalSchedule h) + 104) :=
    Nat.succ_mul ((canonicalSchedule h).depth - 1) (maxEdgeCost (canonicalSchedule h) + 104)
  rw [Nat.sub_add_cancel h1d, Nat.mul_comm ((canonicalSchedule h).depth - 1)] at hmul
  refine ⟨?_, Memory.FramedTriple.mono (c := 96 +
      (routerRoundCostBound (canonicalSchedule h) 0 (canonicalSchedule h).cap +
        idCompressorCostBound (canonicalSchedule h) 1 (canonicalSchedule h).cap) +
      (8 + (maxEdgeCost (canonicalSchedule h) + 104) * ((canonicalSchedule h).depth - 1)))
      ?_ ?_ (fun _ _ hq => hq)⟩
  · dsimp only [RecordKeyPathPre, arg]
    rw [hrz, hrr]
    exact ⟨h1d, hrp, hwp, hls⟩
  · refine hrft.seq Set.subset_union_left ?_
    rw [hrr]
    refine hwft.seq Set.subset_union_right ?_
    refine hlft.call (c₂ := 0) subset_rfl fun rf t ⟨_, _, hlp, hpathf⟩ _ => ?_
    framed_triple_step
    refine ⟨⟨?_, hlp.frontier_eq, hlp.wf, hlp.rep, hlp.pot_eq⟩, hpathf⟩
    rw [hlp.result_eq, st.seeds.levelCoordEquiv_node le_rfl h1d z]
    rfl
  · dsimp only [P]
    rw [Nat.zero_add] at he0
    rw [hmul]
    omega

/-- Postcondition of `deleteFrom_spec`: exact `(quot, val)` return value, frontier equality, word
well-formedness, canonical `TreeMemRep` for `res.1`, amortized memory cost against `rootForestPot`,
and preservation of every `workPathOff` slot outside fields `1 .. 3` of levels `2 .. m₀`. -/
structure DeleteFromPost {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base padCard m₀ : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (res : (canonicalSchedule h).TreeState ×
      Fin ((canonicalSchedule h).quotUniv m₀) × Fin (canonicalSchedule h).valBound)
    (leafRounds : ℕ) (arg : DeleteFromArgs) (s : Memory.State) (r : ℕ × ℕ)
    (t : Memory.State) : Prop where
  /-- Returned `(quot, val)` matches `deleteQuot res` and `deleteVal res`. -/
  res_eq : r = ((deleteQuot res).val, (deleteVal res).val)
  /-- Memory frontier is unchanged. -/
  frontier_eq : t.frontier = s.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w t
  /-- Canonical tree memory representation holds for the post-deletion state `res.1`. -/
  rep : TreeMemRep h w base scheme res.1 padCard t.mem
  /-- Amortized memory cost against the level-`1` root-forest potential `rootForestPot`. -/
  amort_cost : memoryCost (deleteFromGenProg arg) s +
      rootForestPot (canonicalTreeLayout h w base).fe t.mem ≤
    rootForestPot (canonicalTreeLayout h w base).fe s.mem +
      deleteFromCost (canonicalSchedule h) m₀ 1044 leafRounds
  /-- Every field `0`, and every field `0 .. 3` at levels `j < 2` or `m₀ < j ≤ depth`, is unchanged
  in the `workPathOff` scratch stack. -/
  workPath_frame : ∀ j fld, j ≤ (canonicalSchedule h).depth → fld < 4 →
    (fld = 0 ∨ j < 2 ∨ m₀ < j) →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase
      (workPathBitOff (nodeSubEnvOf (canonicalTreeLayout h w base)) j fld)
      (descFieldBits (canonicalSchedule h)) w t.mem =
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase
      (workPathBitOff (nodeSubEnvOf (canonicalTreeLayout h w base)) j fld)
      (descFieldBits (canonicalSchedule h)) w s.mem

/-- Canonical `DeleteFromPre` and `Memory.FramedTriple` specification for `deleteFromGenProg`
([LiLiangYuZhou2024, Section 5.3, Algorithm 3]): for any `1 ≤ m₀ ≤ P.depth` and active key `x` with
`storeLvl x ≤ m₀`, strict lower-load slack at levels `2 .. m₀`, and field-`0` ancestor nodes staged
for `1 ≤ j ≤ m₀`, refines `st.deleteAndGetQuotient` at level `m₀` under `U ≤ 2 ^ w` and
`V < 2 ^ w`, confining writes to scratch and the canonical bitstream, with worst-case cost
`deleteFromCost P m₀ (36 * P.rootSlabSize + 852) leafRounds` and amortized cost
`deleteFromCost P m₀ 1044 leafRounds` against `rootForestPot`. -/
theorem deleteFrom_spec {U V n R p_min q_min p_max q_max w base padCard m₀ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {d : (canonicalSchedule h).PaddedDict}
    {storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V < 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s) (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (hwfp : st.WellFormedPadded scheme d storeLvl)
    (h1₀ : 1 ≤ m₀) (hm₀ : m₀ ≤ (canonicalSchedule h).depth)
    (x : Fin (canonicalSchedule h).paddedUniv)
    (hx_mem : x ∈ (canonicalSchedule h).paddedDom d) (hsl : storeLvl x ≤ m₀)
    (hloads : ∀ j, 2 ≤ j → (hj : j ≤ m₀) → (canonicalSchedule h).nLow j <
      (st.seeds.activeAt ((canonicalSchedule h).paddedDom d) j (hj.trans hm₀)
        (st.seeds.nodeAt j (hj.trans hm₀) x)).card)
    (hnodes : ∀ j, 1 ≤ j → (hj : j ≤ m₀) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase
        (workPathBitOff (nodeSubEnvOf (canonicalTreeLayout h w base)) j 0)
        (descFieldBits (canonicalSchedule h)) w s.mem =
      (st.seeds.nodeAt j (hj.trans hm₀) x).val) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let h1d : 1 ≤ P.depth := h1₀.trans hm₀
    let res := st.deleteAndGetQuotient scheme m₀ h1₀ hm₀
      (st.seeds.nodeAt m₀ hm₀ x) (st.seeds.idAt m₀ h1₀ hm₀ x)
    let leafRounds :=
      DynamicMatching.rounds scheme (st.leaves (st.seeds.nodeAt P.depth le_rfl x)).dom
    let arg : DeleteFromArgs := ⟨queryCoordOneEnvOf tl, tl.mmRep, m₀,
      (st.seeds.nodeAt 1 h1d x).val, (st.seeds.idAt m₀ h1₀ hm₀ x).val⟩
    DeleteFromPre w arg s ∧ Memory.FramedTriple w s (deleteFromGenProg arg)
      (deleteFromCost P m₀ (36 * P.rootSlabSize + 852) leafRounds)
      (Set.Ico base (base + scratchWords P w) ∪
        Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w))
      fun r t => DeleteFromPost h w base padCard m₀ scheme res leafRounds arg s r t := by
  intro P tl h1d res leafRounds arg
  obtain ⟨ch, hch⟩ := exists_delChain hwfp x m₀ h1₀ hm₀ x ⟨hx_mem, rfl, hsl⟩ hloads
  obtain ⟨hds, hdft⟩ := FramedTriple.iterate (n := m₀ - 1) (s := s) (a₀ := ⟨m₀, arg.keyId⟩)
    (Q := DelDownAt h w base padCard scheme st x ch m₀ hm₀ s 1)
    (fun k => DelDownAt h w base padCard scheme st x ch m₀ hm₀ s (m₀ - k))
    ⟨h1₀, le_rfl, ⟨congrArg (fun y => (⟨m₀, (st.seeds.idAt m₀ h1₀ hm₀ y).val⟩ : DelDownState))
      hch.top.symm, rfl, hwf, hrep, rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ _ => by omega⟩
    (fun k hk _ _ hi _ => delDownStep_spec hU hfr hch hnodes (p := m₀ - (k + 1)) (by omega)
      (by omega) ((show m₀ - k = m₀ - (k + 1) + 1 by omega) ▸ hi))
    (fun _ _ hi _ => (show m₀ - (m₀ - 1) = 1 by omega) ▸ hi)
  obtain ⟨_, dmc, _, _, _, ⟨hdr, dfr, dwf, dr, dpot⟩, dsk⟩ := framedTriple_iff_realization.mp hdft
  obtain ⟨v₁, hq0⟩ := (hch.at_lvl 1 le_rfl h1₀).query_eq hwfp le_rfl h1d
    (hwfp.storeLvl_bounds _ (hch.at_lvl 1 le_rfl h1₀).mem).1
  have hq1 := (st.nodeQuery_one scheme le_rfl h1d _ _).symm.trans hq0
  have hv := canonical_rootForestEnvValid h hU hV.le (hfr.trans_eq dfr.symm)
  have ⟨vals, hcore, _⟩ := dr.rootRep
  let u₁ := st.seeds.nodeAt 1 h1d x
  let id₁ := st.seeds.idAt 1 le_rfl h1d (ch 1)
  have hrft := rootDeleteGenProg_framedTriple hv dwf dr.rootRep u₁ id₁
  obtain ⟨_, _, rmod, rwf, rfr, hrr, ram, rrep, rfrm⟩ := framedTriple_iff_realization.mp hrft
  rw [hq1] at hrr
  have hr2 := treeMemRep_of_root_write hU dr (clmul_of_stream_modifies hU (hfr.trans_eq dfr.symm)
    dr.clmulRep rmod) u₁ { st.roots u₁ with table := (st.roots u₁).table.delete id₁ } rfl rrep rfrm
  obtain ⟨hus, huft⟩ := FramedTriple.iterate_potential (n := m₀ - 1) (delUpPot P m₀ _)
    (a₀ := ⟨2, (st.seeds.quotAt 1 le_rfl h1d (ch 1)).val, v₁.val⟩)
    (Q := DelUpAt h w base padCard scheme st x ch m₀ hm₀ s _ m₀)
    (DelUpAt h w base padCard scheme st x ch m₀ hm₀ s _ ∘ (· + 1))
    (DelUpAt.of_eq le_rfl h1₀ ⟨rfl, rfl, rwf, hr2, rfl⟩ (by rw [st.deleteAndGetQuotient_one, hq1,
      Option.getD_some]) (dsk.of_frame fun _ _ _ hhi => rfrm _ _ (Or.inl hhi)))
    (fun _ hk _ _ hi _ => delUpStep_spec hU hV (hfr.trans_eq (rfr.trans dfr).symm) hwfp hch hloads
      hnodes (by omega) hi)
    (fun _ _ hi _ => by rwa [Function.comp_apply, Nat.sub_add_cancel h1₀] at hi)
  obtain ⟨_, umc, _, _, _, ⟨hur, ufr, uwf, urep, upot⟩, usk⟩ := framedTriple_iff_realization.mp huft
  rw [hch.top] at hur urep
  dsimp only [u₁, id₁, arg, tl, P, leafRounds, queryCoordOneEnvOf, subQueryEnvOf]
    at dmc hdr dpot hrr ram umc hur upot hdft hrft huft ⊢
  refine ⟨?_, ?_⟩
  · dsimp only [DeleteFromPre, delDownLoopGenProg]
    rw [hdr, hrr]
    exact ⟨h1₀, hds, ⟨_, _, _, _, _, _, _, _, _, vals, h, hv, hcore, u₁.isLt, id₁.isLt⟩, hus⟩
  · rw [← deleteFrom_cost_eq (canonicalSchedule h) m₀ _ _]
    refine hdft.seq (preForest_sub_delMod h) ?_
    rw [hdr]
    refine hrft.seq Set.subset_union_right ?_
    rw [hrr]
    refine huft.seq (c₂ := 0) (k := fun up => pure (up.quot, up.val)) subset_rfl ?_
    framed_triple_step
    refine ⟨by rw [hur], (ufr.trans rfr).trans dfr, uwf, urep, ?_, usk.1⟩
    simp only [deleteFromGenProg, delDownLoopGenProg, delUpLoopGenProg, memoryCost_bind',
      memoryCost_pure, hdr, hrr]
    rw [upot, ← dpot, ← deleteFrom_cost_eq (canonicalSchedule h) m₀ 1044 _]
    omega

/-- Canonical `DeleteNormalMemPre` and `Memory.FramedTriple` specification for
`deleteNormalMemGenProg` ([LiLiangYuZhou2024, Section 5.3, Algorithm 3]): deletes a present internal
key `z` (`tag = 0` for `idx < U`, `tag = 1` for `U + idx` with `idx < n`) whose removal preserves
`AllGoodSeeds`, refining `st.normalDeleteMem scheme z` under strict `Fits w U` and `V < 2 ^ w`,
confining writes to scratch and the canonical bitstream, with worst-case and amortized costs
`P.depth * (maxEdgeCost P + 104) + deleteFromCost P P.depth rootCost leafRounds` for
`rootCost = 36 * P.rootSlabSize + 852` and `1044` respectively. -/
theorem deleteNormalMem_spec {U V n R p_min q_min p_max q_max w base padCard tag idx : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {d : (canonicalSchedule h).PaddedDict}
    {storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ} {s : Memory.State}
    (hfitU : Fits w U) (hV : V < 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s) (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (hwfp : st.WellFormedPadded scheme d storeLvl) (z : Fin (canonicalSchedule h).paddedUniv)
    (hz_key : (tag = 0 ∧ idx < U ∧ z.val = idx) ∨ (tag = 1 ∧ idx < n ∧ z.val = U + idx))
    (hz_mem : z ∈ (canonicalSchedule h).paddedDom d)
    (hgood' : st.seeds.AllGoodSeeds (((canonicalSchedule h).paddedDom d).erase z)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let leafRounds :=
      DynamicMatching.rounds scheme (st.leaves (st.seeds.nodeAt P.depth le_rfl z)).dom
    let arg : DeleteNormalArgs := ⟨queryEnvOf tl, tl.mmRep, tag, idx⟩
    DeleteNormalMemPre w arg s ∧ Memory.FramedTriple w s (deleteNormalMemGenProg arg)
      (P.depth * (maxEdgeCost P + 104) +
        deleteFromCost P P.depth (36 * P.rootSlabSize + 852) leafRounds)
      (Set.Ico base (base + scratchWords P w) ∪
        Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w))
      fun _ t => t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
        TreeMemRep h w base scheme (st.normalDeleteMem scheme z) padCard t.mem ∧
        memoryCost (deleteNormalMemGenProg arg) s + rootForestPot tl.fe t.mem ≤
          rootForestPot tl.fe s.mem +
            (P.depth * (maxEdgeCost P + 104) + deleteFromCost P P.depth 1044 leafRounds) := by
  intro P tl leafRounds arg
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  obtain ⟨hrkp, hrkft⟩ := recordKeyPath_spec hfitU hfr hwf hrep z hz_key
  obtain ⟨_, hrkmc, _, ⟨hrkr, hrkfr, hrkwf, hrkrep, hrkpot⟩, hpath⟩ :=
    framedTriple_iff_realization.mp hrkft
  obtain ⟨hdfp, hdfft⟩ := deleteFrom_spec hfitU.le hV (hfr.trans_eq hrkfr.symm) hrkwf hrkrep hwfp
    h1d le_rfl z hz_mem (hwfp.storeLvl_bounds z hz_mem).2
    (fun j hj2 hj => ((st.seeds.allGoodSeeds_erase_iff hwfp.goodSeeds hz_mem).mp hgood').2 j
      (Nat.one_le_of_lt hj2) hj) (fun j hj1 hj => (hpath j hj1 hj hj).1)
  obtain ⟨_, _, _, ⟨_, hdffr, hdfwf, hdfrep, hdfam, _⟩⟩ := framedTriple_iff_realization.mp hdfft
  let prk := recordKeyPathGenProg ⟨subQueryEnvOf (canonicalTreeLayout h w base),
    (canonicalTreeLayout h w base).dl.univ, (canonicalTreeLayout h w base).dl.branchBits0, tag, idx⟩
  let pdf := deleteFromGenProg ⟨queryCoordOneEnvOf (canonicalTreeLayout h w base),
    (canonicalTreeLayout h w base).mmRep, (canonicalSchedule h).depth,
    (st.seeds.nodeAt 1 h1d z).val, (st.seeds.idAt (canonicalSchedule h).depth h1d le_rfl z).val⟩
  have harg_rk : (⟨(queryEnvOf tl).coordOne.sub, (queryEnvOf tl).univ,
      (queryEnvOf tl).branchBits0, tag, idx⟩ : RecordKeyPathArgs) =
      ⟨subQueryEnvOf (canonicalTreeLayout h w base), (canonicalTreeLayout h w base).dl.univ,
        (canonicalTreeLayout h w base).dl.branchBits0, tag, idx⟩ := rfl
  have hmc : memoryCost (deleteNormalMemGenProg arg) s =
      memoryCost prk s + memoryCost pdf ((Memory.spec 0).clientState s prk) := by
    dsimp only [deleteNormalMemGenProg, arg]
    rw [memoryCost_bind', harg_rk, hrkr, memoryCost_bind', memoryCost_pure]
    rfl
  refine ⟨?_, ?_⟩
  · dsimp only [DeleteNormalMemPre, arg]
    rw [harg_rk, hrkr]
    exact ⟨hrkp, hdfp⟩
  · refine hrkft.seq (Set.union_subset_union_right _ (forest_ico_subset_stream h)) ?_
    rw [hrkr]
    dsimp only [P, tl, leafRounds, prk, pdf] at hdfft hdfam hmc ⊢
    rw [← Nat.add_zero (deleteFromCost _ _ (36 * _ + 852) _)]
    refine hdfft.seq (c₂ := 0) (k := fun _ => pure ()) subset_rfl ?_
    framed_triple_step
    refine ⟨hdffr.trans hrkfr, hdfwf, by rwa [st.normalDeleteMem_eq scheme z], ?_⟩
    rw [hmc, ← hrkpot]
    omega

/-! ## Section 4: Non-Vacuity Witness -/

/-- Canonical `ValidRegime` witness (reusing `Ops.exists_validRegime_three_le_depth`).
Unconditionally certifies all three `realizes_*` certificates, `3 ≤ P.depth`, `Fits w U`,
`V < 2 ^ w`, zero leaf-round dependence of `deleteFromCost` at `m₀ = 2 < P.depth`, concrete
`embedReal 0` and `sentinelKey 0`, and `DeleteFromPre` plus `Memory.FramedTriple` (with amortized
cost) at `m₀ = 1` returning `(0, 0)` on an empty root forest initialized via
`rootInitAllGenProg_framedTriple` (no `TreeMemRep`). The `recordKeyPath_spec`, `deleteFrom_spec`
(`m₀ = 2`), and `deleteNormalMem_spec` (`tag = 0`, `tag = 1`) conclusions are conditional on
`TreeMemRep` and the stated premises because coordinate routing requires `ClmulTabRep`,
`TrinomialParamsValid`, and encoded `LevelDesc` rows not built in this module. -/
private example :
    Realizes .exact recordKeyPathGenProg WordEncoding.encode WordEncoding.encode
      RecordKeyPathPre (fun _ _ => 0) ∧
    Realizes .exact deleteFromGenProg WordEncoding.encode WordEncoding.encode
      DeleteFromPre (fun _ _ => 0) ∧
    Realizes .exact deleteNormalMemGenProg WordEncoding.encode WordEncoding.encode
      DeleteNormalMemPre (fun _ _ => 0) ∧
    ∃ (U V n R w : ℕ) (h : ValidRegime U V n R 1 1 1 1),
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      3 ≤ P.depth ∧ Fits w U ∧ V < 2 ^ w ∧
      deleteFromCost P 2 1044 99 = maxEdgeCost P + 606 + 1044 ∧
      (∃ s₁ : Memory.State,
        let arg₁ : DeleteFromArgs := ⟨queryCoordOneEnvOf tl, tl.mmRep, 1, 0, 0⟩
        DeleteFromPre w arg₁ s₁ ∧ Memory.FramedTriple w s₁ (deleteFromGenProg arg₁)
          (deleteFromCost P 1 (36 * P.rootSlabSize + 852) 0)
          (Set.Ico tl.fe.streamBase (tl.fe.streamBase + packedWords (layoutTotalBits h) 1 w))
          fun r t => r = (0, 0) ∧ t.frontier = s₁.frontier ∧ Memory.WellFormed w t ∧
            memoryCost (deleteFromGenProg arg₁) s₁ + rootForestPot tl.fe t.mem ≤
              rootForestPot tl.fe s₁.mem + deleteFromCost P 1 1044 0) ∧
      ∃ (xr xs : Fin P.paddedUniv), xr.val = 0 ∧ xs.val = U ∧
        ∀ scheme st d storeLvl padCard s, totalSpaceWords h w ≤ s.frontier →
          Memory.WellFormed w s → TreeMemRep h w 0 scheme st padCard s.mem →
          RecordKeyPathPre w ⟨subQueryEnvOf tl, tl.dl.univ, tl.dl.branchBits0, 0, 0⟩ s ∧
          (st.WellFormedPadded scheme d storeLvl →
            (xr ∈ P.paddedDom d → storeLvl xr ≤ 2 → DelLoads st.seeds d xr 2 P.two_le_depth →
              DelNodes h w 0 st.seeds xr 2 P.two_le_depth s.mem →
              DeleteFromPre w ⟨queryCoordOneEnvOf tl, tl.mmRep, 2,
                (st.seeds.nodeAt 1 (Nat.one_le_of_lt P.two_le_depth) xr).val,
                (st.seeds.idAt 2 (by decide) P.two_le_depth xr).val⟩ s) ∧
            (xr ∈ P.paddedDom d → st.seeds.AllGoodSeeds ((P.paddedDom d).erase xr) →
              DeleteNormalMemPre w ⟨queryEnvOf tl, tl.mmRep, 0, 0⟩ s) ∧
            (xs ∈ P.paddedDom d → st.seeds.AllGoodSeeds ((P.paddedDom d).erase xs) →
              DeleteNormalMemPre w ⟨queryEnvOf tl, tl.mmRep, 1, 0⟩ s)) := by
  obtain ⟨L, h, h3⟩ := exists_validRegime_three_le_depth
  let w := 2 * L + 1
  have hfitU : Fits w (2 ^ (2 * L)) := Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _)
  have hV : 2 < 2 ^ w := (h.two_le_n.trans ((Nat.le_mul_of_pos_left _ Nat.two_pos).trans
    h.two_mul_n_le_univ)).trans_lt hfitU
  let s₀ : Memory.State := { mem := fun _ => 0, frontier := totalSpaceWords h w }
  have ⟨_, _, hsp⟩ := fits_layoutTotalBits_and_space h hfitU.le hV.le
  have hwf₀ : Memory.WellFormed w s₀ :=
    ⟨hsp.trans (validRegime_eight_mul_n_mul_w_lt_two_pow h hfitU.le), fun _ => Nat.two_pow_pos w⟩
  have hv₀ := canonical_rootForestEnvValid (base := 0) h hfitU.le hV.le (s := s₀)
    (Nat.zero_add _).le
  have hinit := rootInitAllGenProg_framedTriple hv₀ hwf₀ rfl
  let s₁ := (Memory.spec 0).clientState s₀ (rootInitAllGenProg (canonicalTreeLayout h w 0).fe)
  obtain ⟨_, _, _, hwf₁, hfr₁, _, hrep₁, _⟩ := framedTriple_iff_realization.mp hinit
  have hv₁ := hv₀.of_frontier hfr₁.ge
  let u₀ : Fin ((canonicalSchedule h).numNodes 1) := ⟨0, (canonicalSchedule h).numNodes_pos 1⟩
  let k₀ : Fin (2 ^ (canonicalSchedule h).idBits 1) := ⟨0, Nat.two_pow_pos _⟩
  let P := canonicalSchedule h
  let xr : Fin P.paddedUniv :=
    P.embedReal ⟨0, (Nat.two_pow_pos (2 * L)).trans_eq (canonicalSchedule_univ h).symm⟩
  let xs : Fin P.paddedUniv :=
    P.sentinelKey ⟨0, (Nat.two_pow_pos L).trans_eq (canonicalSchedule_cap h).symm⟩
  refine ⟨realizes_recordKeyPathGen, realizes_deleteFromGen, realizes_deleteNormalMemGen,
    2 ^ (2 * L), 2, 2 ^ L, 2 ^ L, w, h, h3, hfitU, hV, ?_, ⟨s₁, ?_⟩,
    xr, xs, rfl, canonicalSchedule_univ h, fun _ _ _ _ _ s hfr hwf hrep => ?_⟩
  · dsimp only [deleteFromCost]
    rw [ite_eq_right (show 2 ≠ (canonicalSchedule h).depth by omega),
      show 2 - 1 = 1 from rfl, Nat.one_mul, Nat.add_zero]
  · have ⟨vals, hcore, _⟩ := hrep₁
    have hrft := rootDeleteGenProg_framedTriple hv₁ hwf₁ hrep₁ u₀ k₀
    obtain ⟨_, _, _, hrwf, hrfr, hrr, hram, _⟩ := framedTriple_iff_realization.mp hrft
    rw [StorageTable.query_empty] at hrr
    have hc1 (rc : ℕ) : deleteFromCost (canonicalSchedule h) 1 rc 0 = rc := by
      rw [deleteFromCost, ite_eq_right (show 1 ≠ (canonicalSchedule h).depth by omega),
        show 1 - 1 = 0 from rfl, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    dsimp only [u₀, k₀] at hrft hrwf hrfr hrr hram
    refine ⟨?_, ?_⟩
    · dsimp only [DeleteFromPre, delDownLoopGenProg, queryCoordOneEnvOf]
      rw [show 1 - 1 = 0 from rfl, iterate, StateTransitionSpec.clientState_pure,
        StateTransitionSpec.clientResult_pure]
      exact ⟨le_rfl, trivial, ⟨_, _, _, _, _, _, _, _, _, vals, h, hv₁, hcore,
        u₀.isLt, k₀.isLt⟩, trivial⟩
    · simp only [deleteFromGenProg, delDownLoopGenProg, delUpLoopGenProg, queryCoordOneEnvOf,
        Nat.sub_self, iterate, pure_bind, hc1]
      rw [← Nat.add_zero (36 * _ + 852)]
      refine hrft.seq (c₂ := 0) (k := fun rd => pure (rd.quot, rd.val)) subset_rfl ?_
      framed_triple_step
      refine ⟨by rw [hrr], hrfr, hrwf, ?_⟩
      rwa [memoryCost_bind', memoryCost_pure, Nat.add_zero]
  · have hfr0 : 0 + totalSpaceWords h w ≤ s.frontier := (Nat.zero_add _).le.trans hfr
    exact ⟨(recordKeyPath_spec hfitU hfr0 hwf hrep xr (Or.inl ⟨rfl, Nat.two_pow_pos _, rfl⟩)).1,
      fun hwfp => ⟨fun hm hsl hld hnd => (deleteFrom_spec hfitU.le hV hfr0 hwf hrep hwfp
          (by decide) P.two_le_depth xr hm hsl hld hnd).1,
        fun hm hg => (deleteNormalMem_spec hfitU hV hfr0 hwf hrep hwfp xr
          (Or.inl ⟨rfl, Nat.two_pow_pos _, rfl⟩) hm hg).1,
        fun hm hg => (deleteNormalMem_spec hfitU hV hfr0 hwf hrep hwfp xs
          (Or.inr ⟨rfl, Nat.two_pow_pos _, canonicalSchedule_univ h⟩) hm hg).1⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DeleteOps

end
