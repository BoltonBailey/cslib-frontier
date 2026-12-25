/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PathCheck.InsertWalk
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreePathCheck
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg.Cost

/-!
# Exact Insertion Path-Goodness Check (`PathCheck.Insert`)

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Sections 5.3 and 5.5). Composes `Ops.RouteZero`, `RootStorage.Query`, `Ops.NodeEnv`,
`InnerStorageWait`, `Ops.NodeQuery`, `PathCheck.InsertWalk`, and the pure insertion equivalences in
`TreePathCheck` into the deterministic Word-RAM checker `checkInsertPathGoodGenProg` dispatching
between normal fresh insertion (Section 5.3) and rehashing (Section 5.5, Algorithm 4):

1. **Arguments, cost bound, and program (`InsCheckArgs`, `checkInsertPathGoodCost`,
   `checkInsertPathGoodGenProg`, `CheckInsertPathGoodPre`)**: takes `QueryEnv` directly (`62`-word
   `InsCheckArgs`, with no extra `workRadixArrOff` word because `PathCheck.InsertWalk` stages both
   `nodeAt` and `idAt` inside `workPathOffOf P`), routes a fresh internal key `(tag, idx)` to its
   level-1 coordinate, returns `0` if the level-1 root count equals `tableCap 1`, returns `1` on a
   level-1 `rootQueryGenProg` ID hit, and otherwise runs a bounded `depth - 1` downward loop over
   `m = 1 .. depth - 1`. Each step stages `(nodeAt m x, idAt m x)` (`8` calls), advances
   `m → m + 1` (`96` fixed calls plus edge routing), checks waiting-list capacity and membership at
   `m + 1` (`152 = 144 + 2 + 6` calls), probes `nodeQuerySubGenProg` (`54` calls, giving `310`
   fixed calls per step), and invokes `collWalkGenProg` only on a storage hit (`0` `rand` calls).
2. **Realizability and canonical specification (`realizes_checkInsertPathGoodGen`,
   `checkInsertPathGood_spec`)**: certifies uniform parameter-free `Realizes .exact` (`work = 0`)
   and a `Memory.FramedTriple` with `PathCheckPost` and frame `queryModSet h w base` (leaving the
   `clmul` table and the root-forest/payload tail outside the frame) under strict `Fits w U`
   (required by top-level routing), `V < 2 ^ w` (required by `nodeQuerySub_spec`), freshness
   `x ∉ paddedDom d`, and the post-insertion upper root bound `#(insert x (paddedDom d)) ≤ nHigh 0`
   (the lower bound follows from `WellFormedPadded`). On the fast path (`res = depth + 1`) and at
   `res = 0`, zero backward walks execute; when `1 ≤ res ≤ depth`, the at most
   `(depth - res + 1) ^ 2` backward steps are absorbed into `P.nFloor res * (maxEdgeCost P + 100)`
   via `sq_diff_le_nFloor`.

## Main definitions

* `PathCheck.InsCheckArgs`, `PathCheck.encInsCheckArgs`: `62`-word argument record
  `(env, tag, idx)` and its faithful register encoding.
* `PathCheck.checkInsertPathGoodCost`: result-indexed memory-cost bound for
  `checkInsertPathGoodGenProg`.
* `PathCheck.checkInsertPathGoodGenProg`, `PathCheck.CheckInsertPathGoodPre`: exact fresh-insertion
  path-goodness checker and its safety domain.

## Main results

* `PathCheck.realizes_checkInsertPathGoodGen`: uniform parameter-free `Realizes .exact`
  (`work = 0`) certificate for `checkInsertPathGoodGenProg`.
* `PathCheck.checkInsertPathGood_spec`: canonical `CheckInsertPathGoodPre` and
  `Memory.FramedTriple` specification for `checkInsertPathGoodGenProg` (reusing `PathCheckPost` and
  `queryModSet`).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PathCheck

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.SubconstantRedundancy.PathCheck
open Cslib.DataStructure.Dictionary.SubconstantRedundancy.TreeSchedule.SeedAssignment
open Cslib.DataStructure.Dictionary.SubconstantRedundancy.TreeSchedule.TreeState
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageWait
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage

/-! ## Section 1: Arguments, Cost Bound, Programs, and Realizability -/

/-- `62`-word argument bundle `(env, tag, idx)` for `checkInsertPathGoodGenProg`. -/
structure InsCheckArgs where
  /-- External dictionary query and routing environment (`60` words). -/
  env : QueryEnv
  /-- Key-kind tag (`0` for a real key `idx < U`, `1` for a sentinel key `U + idx`). -/
  tag : ℕ
  /-- Key index within the real universe (`< U`) or sentinel range (`< n`). -/
  idx : ℕ
  deriving DecidableEq

/-- Faithful `62`-word register encoding of `InsCheckArgs`. -/
word_enc_structure encInsCheckArgs : InsCheckArgs where
  env : encQueryEnv, tag : wordWords, idx : wordWords

instance : WordEncoding InsCheckArgs := ⟨62, encInsCheckArgs⟩

/-- Result-indexed memory-cost bound for `checkInsertPathGoodGenProg`: top-level `0 → 1` routing,
root-count read, and root lookup (`368 = 96 + 2 + 270 = 310 + 58` fixed calls) plus `depth - 1`
downward steps (`310 = 8 + 96 + 152 + 54` fixed calls each), and when `1 ≤ res ≤ depth`, at most
`(depth - res + 1) ^ 2 ≤ P.nFloor res` backward collision-walk steps of cost
`maxEdgeCost P + 100` each (`0` backward steps when `res = 0` or `res = depth + 1`). -/
@[expose] def checkInsertPathGoodCost (P : TreeSchedule) (res : ℕ) : ℕ :=
  P.depth * (maxEdgeCost P + 310) + 58 +
    if 1 ≤ res ∧ res ≤ P.depth then P.nFloor res * (maxEdgeCost P + 100) else 0

private def insCheckWaitGenProg : NodeKeySubArgs × ℕ → Memory.Prog ℕ
  | (a, best) => do
    let we ← buildNodeWaitEnvGenProg ((waitParamsOfSub a.env, a.level + 1), a.node)
    let wlen ← readBitsAtGenProg ⟨we.streamBase, we.waitBitOff, we.cntBits, we.w⟩
    let lk ← waitLookupGenProg (we, a.key)
    let b1 := if wlen = we.cap then (if a.level < best then a.level else best) else best
    pure (if lk.1 = 1 then (if a.level + 1 < b1 then a.level + 1 else b1) else b1)

private structure InsCheckWaitPre (w : ℕ) (p : NodeKeySubArgs × ℕ) (s : Memory.State) : Prop where
  one_le_w : 1 ≤ w
  fit_lvl_succ : Fits w (p.1.level + 1)
  env_pre : BuildNodeWaitEnvPre w ((waitParamsOfSub p.1.env, p.1.level + 1), p.1.node) s
  cnt_pre :
    let we := (Memory.spec 0).clientResult s
      (buildNodeWaitEnvGenProg ((waitParamsOfSub p.1.env, p.1.level + 1), p.1.node))
    BitAccessPre w ⟨we.streamBase, we.waitBitOff, we.cntBits, we.w⟩ s
  lookup_pre :
    let we := (Memory.spec 0).clientResult s
      (buildNodeWaitEnvGenProg ((waitParamsOfSub p.1.env, p.1.level + 1), p.1.node))
    WaitKeyPre w (we, p.1.key) s

private theorem realizes_insCheckWaitGen :
    Realizes .exact insCheckWaitGenProg
      (WordEncoding.encode (α := NodeKeySubArgs × ℕ))
      (WordEncoding.encode (α := ℕ))
      InsCheckWaitPre (fun _ _ => 0) := by
  realize [realizes_buildNodeWaitEnvGen, realizes_readBitsAtGen, realizes_waitLookupGen]
  all_goals
    rcases d with ⟨a, best⟩
    obtain ⟨hw1, hfit, hep, hcp, hlp⟩ := h
    have h1w : 1 < 2 ^ w := Nat.one_lt_two_pow (Nat.one_le_iff_ne_zero.mp hw1)
    dsimp only [Fits] at *
    try rw [clientState_readBitsAtGenProg]
    try rw [(buildNodeWaitEnv_state_and_cost _ _ _ _).1]
    first
    | exact hep
    | exact hcp
    | exact hlp
    | omega

private def insCheckStepGenProg : SubQueryEnv × PathScanState → Memory.Prog PathScanState
  | (env, st) => do
    insWritePathPairGenProg ⟨env.ns, st.level, st.coord.node, st.coord.id⟩
    let cNext ← stepGlobalCoordFwdGenProg ⟨env.descEnv, st.level, st.coord⟩
    let b2 ← insCheckWaitGenProg (⟨env.ns, st.level, cNext.node, cNext.id⟩, st.best)
    let nq ← nodeQuerySubGenProg ⟨env.ns, st.level + 1, cNext.node, cNext.id⟩
    if nq.found = 1 then do
      let cw ← collWalkGenProg ⟨env, st.level + 1, ⟨cNext.node, cNext.id, nq.quot⟩⟩
      pure ⟨st.level + 1, cNext, if cw < b2 then cw else b2⟩
    else
      pure ⟨st.level + 1, cNext, b2⟩

private structure InsCheckStepPre (w : ℕ) (p : SubQueryEnv × PathScanState)
    (s : Memory.State) : Prop where
  write_pre : InsWritePathPairPre w ⟨p.1.ns, p.2.level, p.2.coord.node, p.2.coord.id⟩ s
  step_pre :
    let s₁ := (Memory.spec 0).clientState s
      (insWritePathPairGenProg ⟨p.1.ns, p.2.level, p.2.coord.node, p.2.coord.id⟩)
    StepGlobalCoordFwdPre w ⟨p.1.descEnv, p.2.level, p.2.coord⟩ s₁
  wait_pre :
    let s₁ := (Memory.spec 0).clientState s
      (insWritePathPairGenProg ⟨p.1.ns, p.2.level, p.2.coord.node, p.2.coord.id⟩)
    let ps := stepGlobalCoordFwdGenProg ⟨p.1.descEnv, p.2.level, p.2.coord⟩
    let cNext := (Memory.spec 0).clientResult s₁ ps
    let s₂ := (Memory.spec 0).clientState s₁ ps
    InsCheckWaitPre w (⟨p.1.ns, p.2.level, cNext.node, cNext.id⟩, p.2.best) s₂
  query_pre :
    let s₁ := (Memory.spec 0).clientState s
      (insWritePathPairGenProg ⟨p.1.ns, p.2.level, p.2.coord.node, p.2.coord.id⟩)
    let ps := stepGlobalCoordFwdGenProg ⟨p.1.descEnv, p.2.level, p.2.coord⟩
    let cNext := (Memory.spec 0).clientResult s₁ ps
    let s₂ := (Memory.spec 0).clientState s₁ ps
    let s₃ := (Memory.spec 0).clientState s₂
      (insCheckWaitGenProg (⟨p.1.ns, p.2.level, cNext.node, cNext.id⟩, p.2.best))
    NodeQuerySubPre w ⟨p.1.ns, p.2.level + 1, cNext.node, cNext.id⟩ s₃
  walk_pre :
    let s₁ := (Memory.spec 0).clientState s
      (insWritePathPairGenProg ⟨p.1.ns, p.2.level, p.2.coord.node, p.2.coord.id⟩)
    let ps := stepGlobalCoordFwdGenProg ⟨p.1.descEnv, p.2.level, p.2.coord⟩
    let cNext := (Memory.spec 0).clientResult s₁ ps
    let s₂ := (Memory.spec 0).clientState s₁ ps
    let s₃ := (Memory.spec 0).clientState s₂
      (insCheckWaitGenProg (⟨p.1.ns, p.2.level, cNext.node, cNext.id⟩, p.2.best))
    let pq := nodeQuerySubGenProg ⟨p.1.ns, p.2.level + 1, cNext.node, cNext.id⟩
    let nq := (Memory.spec 0).clientResult s₃ pq
    let s₄ := (Memory.spec 0).clientState s₃ pq
    nq.found = 1 → CollWalkPre w ⟨p.1, p.2.level + 1, ⟨cNext.node, cNext.id, nq.quot⟩⟩ s₄

private theorem realizes_insCheckStepGen :
    Realizes .exact insCheckStepGenProg
      (WordEncoding.encode (α := SubQueryEnv × PathScanState))
      (WordEncoding.encode (α := PathScanState))
      InsCheckStepPre (fun _ _ => 0) := by
  realize [realizes_insWritePathPairGen, realizes_stepGlobalCoordFwdGen,
    realizes_insCheckWaitGen, realizes_nodeQuerySubGen, realizes_collWalkGen]
  all_goals
    rcases d with ⟨env, st⟩
    obtain ⟨hwp, hsp, hws, hnq, hcw⟩ := h
    have h1w : 1 < 2 ^ w := Nat.one_lt_two_pow (Nat.one_le_iff_ne_zero.mp hws.one_le_w)
    have hfit : st.level + 1 < 2 ^ w := hws.fit_lvl_succ
    dsimp only [Fits] at *
    first
    | exact hwp
    | exact hsp
    | exact hws
    | exact hnq
    | exact hcw ‹_›
    | omega

private def insCheckLoopGenProg :
    (SubQueryEnv × PathScanState) × ℕ → Memory.Prog PathScanState :=
  fun ((env, st₀), fuel) => iterate insCheckStepGenProg env fuel st₀

private theorem realizes_insCheckLoopGen :
    Realizes .exact insCheckLoopGenProg
      (WordEncoding.encode (α := (SubQueryEnv × PathScanState) × ℕ))
      (WordEncoding.encode (α := PathScanState))
      (fun w ((env, st₀), fuel) s =>
        iterationSafe insCheckStepGenProg InsCheckStepPre w env fuel st₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ (WordEncoding.encode (α := SubQueryEnv))
    (WordEncoding.encode (α := PathScanState)) realizes_insCheckStepGen
    fun ⟨env, st⟩ s => by
      dsimp only [insCheckStepGenProg, insCheckWaitGenProg]
      prog_cost [memoryCost_readBitsAtGenProg]

/-- Exact fresh-insertion path-goodness checker ([LiLiangYuZhou2024, Sections 5.3 and 5.5]): routes
`(a.tag, a.idx)` to its level-1 coordinate, returns `0` if the level-1 root table is at capacity
`fe.tableCap1`, returns `1` on a level-1 `rootQueryGenProg` ID hit, and otherwise scans levels
`2` through `depth` while staging `(node, id)` in `workPathOffOf P`, checking waiting-list capacity
and membership, and running `collWalkGenProg` on each storage hit to return `depth + 1` if all
levels remain good or the exact minimum failing level `≤ depth` (`0` `rand` calls). -/
def checkInsertPathGoodGenProg (a : InsCheckArgs) : Memory.Prog ℕ := do
  let fe := a.env.coordOne.fe
  let sub := a.env.coordOne.sub
  let depth := sub.ns.ls.depth
  let c1 ← routeKeyToCoordOneGenProg (a.env.routeZeroEnv, (a.tag, a.idx))
  let rc ← readBitsAtGenProg
    ⟨fe.streamBase, fe.forestBitOff + 2 * c1.node * fe.ptrBits, fe.ptrBits, fe.w⟩
  if rc = fe.tableCap1 then
    pure 0
  else do
    let rq ← rootQueryGenProg (fe, (c1.node, c1.id))
    if rq.hitFlag = 1 then
      pure 1
    else do
      let res ← insCheckLoopGenProg ((sub, ⟨1, c1, depth + 1⟩), depth - 1)
      pure res.best

private structure CheckInsertPathGoodPreBody (w : ℕ) (a : InsCheckArgs)
    (s : Memory.State) : Prop where
  depth_pos : 1 ≤ a.env.coordOne.sub.ns.ls.depth
  ptr_pos : 1 ≤ a.env.coordOne.fe.ptrBits
  fit_depth_succ : Fits w (a.env.coordOne.sub.ns.ls.depth + 1)
  route_pre : RouteKeyToCoordOnePre w (a.env.routeZeroEnv, (a.tag, a.idx)) s
  fit_count_off :
    let fe := a.env.coordOne.fe
    let c1 := (Memory.spec 0).clientResult s
      (routeKeyToCoordOneGenProg (a.env.routeZeroEnv, (a.tag, a.idx)))
    Fits w (fe.forestBitOff + 2 * c1.node * fe.ptrBits)
  count_read_pre :
    let fe := a.env.coordOne.fe
    let pr := routeKeyToCoordOneGenProg (a.env.routeZeroEnv, (a.tag, a.idx))
    let c1 := (Memory.spec 0).clientResult s pr
    let s₁ := (Memory.spec 0).clientState s pr
    BitAccessPre w ⟨fe.streamBase, fe.forestBitOff + 2 * c1.node * fe.ptrBits, fe.ptrBits, fe.w⟩ s₁
  root_pre :
    let fe := a.env.coordOne.fe
    let pr := routeKeyToCoordOneGenProg (a.env.routeZeroEnv, (a.tag, a.idx))
    let c1 := (Memory.spec 0).clientResult s pr
    let s₁ := (Memory.spec 0).clientState s pr
    let rc := readBitsAt fe.streamBase (fe.forestBitOff + 2 * c1.node * fe.ptrBits)
      fe.ptrBits fe.w s₁.mem
    rc ≠ fe.tableCap1 → RootPointOpPre w (fe, (c1.node, c1.id)) s₁
  loop_safe :
    let fe := a.env.coordOne.fe
    let sub := a.env.coordOne.sub
    let depth := sub.ns.ls.depth
    let pr := routeKeyToCoordOneGenProg (a.env.routeZeroEnv, (a.tag, a.idx))
    let c1 := (Memory.spec 0).clientResult s pr
    let s₁ := (Memory.spec 0).clientState s pr
    let rc := readBitsAt fe.streamBase (fe.forestBitOff + 2 * c1.node * fe.ptrBits)
      fe.ptrBits fe.w s₁.mem
    let pq := rootQueryGenProg (fe, (c1.node, c1.id))
    let rq := (Memory.spec 0).clientResult s₁ pq
    let s₂ := (Memory.spec 0).clientState s₁ pq
    rc ≠ fe.tableCap1 → rq.hitFlag ≠ 1 →
      iterationSafe insCheckStepGenProg InsCheckStepPre w sub (depth - 1) ⟨1, c1, depth + 1⟩ s₂

/-- Safety domain for `checkInsertPathGoodGenProg`: positive depth and root pointer width,
`Fits w (depth + 1)`, top-level `0 → 1` routing, overflow-free level-1 root-count read, conditional
level-1 `rootQueryGenProg` safety, and conditional iteration safety for the `depth - 1` downward
insertion-check steps. -/
def CheckInsertPathGoodPre (w : ℕ) (a : InsCheckArgs) (s : Memory.State) : Prop :=
  CheckInsertPathGoodPreBody w a s

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for
`checkInsertPathGoodGenProg`. -/
theorem realizes_checkInsertPathGoodGen :
    Realizes .exact checkInsertPathGoodGenProg WordEncoding.encode WordEncoding.encode
      CheckInsertPathGoodPre (fun _ _ => 0) := by
  realize [realizes_routeKeyToCoordOneGen, realizes_readBitsAtGen, realizes_rootQueryGen,
    realizes_insCheckLoopGen]
  all_goals
    obtain ⟨hd1, hptr1, hfit_d1, hr, hfit_off, hrb, hroot, hloop⟩ := h
    obtain ⟨h2w, h2u, hoff⟩ := rootCount_route_arith hr hptr1 hfit_off
    dsimp only [Fits] at *
    try rw [clientState_readBitsAtGenProg] at *
    try rw [clientResult_readBitsAtGenProg] at *
    first
    | exact hr
    | exact hrb
    | exact hroot ‹_›
    | exact hloop ‹_› ‹_›
    | omega

/-! ## Section 2: Pure Insertion Invariant and Cost Helpers -/

private def InsBadAt {P : TreeSchedule}
    (st : P.TreeState) (d : P.PaddedDict) (x : Fin P.paddedUniv) (ℓ : ℕ) : Prop :=
  ∃ (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth),
    (∃ y ∈ st.seeds.activeAt (P.paddedDom d) ℓ hℓ (st.seeds.nodeAt ℓ hℓ x),
      st.seeds.idAt ℓ h1 hℓ y = st.seeds.idAt ℓ h1 hℓ x) ∨
    (∃ hlt : ℓ < P.depth,
      (st.nodeWait (ℓ + 1) (Nat.succ_le_succ h1) hlt (st.seeds.nodeAt (ℓ + 1) hlt x)).dom.card =
        P.waitCap (ℓ + 1))

private theorem insBadAt_of_same {P : TreeSchedule} {st : P.TreeState} {d : P.PaddedDict}
    {x y : Fin P.paddedUniv} {j : ℕ} (hy : y ∈ P.paddedDom d)
    (hs : SameNodeId st.seeds x y j) : InsBadAt st d x j :=
  let ⟨h1, hj, hn, hi⟩ := hs
  ⟨h1, hj, Or.inl ⟨y, mem_activeAt_iff.mpr ⟨hy, hn⟩, hi⟩⟩

private structure InsBestBound {P : TreeSchedule} (st : P.TreeState) (d : P.PaddedDict)
    (x : Fin P.paddedUniv) (lim best : ℕ) : Prop where
  lim_le : lim ≤ best
  le_sent : best ≤ P.depth + 1
  bad_of_le : best ≤ P.depth → InsBadAt st d x best

private theorem InsBestBound.min_of_bad {P : TreeSchedule} {st : P.TreeState} {d : P.PaddedDict}
    {x : Fin P.paddedUniv} {lim best cand : ℕ}
    (hb : InsBestBound st d x lim best) (hmin : ∀ j < lim, ¬ InsBadAt st d x j)
    (hbad : InsBadAt st d x cand) :
    let b' := if cand < best then cand else best
    InsBestBound st d x lim b' ∧ b' ≤ best ∧ b' ≤ cand := by
  have ⟨_, hcd, _⟩ := hbad
  dsimp only
  split_ifs with hlt
  · exact ⟨⟨Nat.le_of_not_lt fun h => hmin cand h hbad, Nat.le_succ_of_le hcd, fun _ => hbad⟩,
      hlt.le, le_rfl⟩
  · exact ⟨hb, le_rfl, Nat.le_of_not_lt hlt⟩

private theorem InsBestBound.update {P : TreeSchedule} {st : P.TreeState} {d : P.PaddedDict}
    {x : Fin P.paddedUniv} {lim best cand : ℕ} {c : Prop} [Decidable c]
    (hb : InsBestBound st d x lim best) (hmin : ∀ j < lim, ¬ InsBadAt st d x j)
    (hc : c → InsBadAt st d x cand) :
    let b' := if c then (if cand < best then cand else best) else best
    InsBestBound st d x lim b' ∧ b' ≤ best ∧ (c → b' ≤ cand) := by
  dsimp only
  by_cases h : c
  · rw [ite_eq_left h]
    obtain ⟨hb', hle, hcand⟩ := hb.min_of_bad hmin (hc h)
    exact ⟨hb', hle, fun _ => hcand⟩
  · rw [ite_eq_right h]
    exact ⟨hb, le_rfl, fun h' => absurd h' h⟩

private theorem not_stored_coll_of_nodeQuery_none {P : TreeSchedule}
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwfp : st.WellFormedPadded scheme d storeLvl) {m : ℕ} (h1 : 1 ≤ m) (hm : m ≤ P.depth)
    {x y : Fin P.paddedUniv}
    (hq : st.nodeQuery scheme m h1 hm (st.seeds.nodeAt m hm x) (st.seeds.idAt m h1 hm x) = none)
    (hy : y ∈ P.paddedDom d) (hs : SameNodeId st.seeds x y m) : storeLvl y ≠ m := by
  obtain ⟨_, _, hn, hi⟩ := hs
  obtain ⟨vy, hdy⟩ := Option.isSome_iff_exists.mp ((P.mem_paddedDom_iff d y).mp hy)
  intro hsl
  have hqy := hwfp.query_eq_of_storeLvl m h1 hm _ y vy hdy hn hsl
  rw [hi, hq] at hqy
  exact Option.some_ne_none _ hqy.symm

private structure InsBestOk {P : TreeSchedule} (st : P.TreeState) (d : P.PaddedDict)
    (storeLvl : Fin P.paddedUniv → ℕ) (x : Fin P.paddedUniv) (lim m best : ℕ) : Prop where
  bound : InsBestBound st d x lim best
  wait_cap : ∀ j (h1 : 1 ≤ j) (_hj : j < m) (hd : j < P.depth),
    (st.nodeWait (j + 1) (Nat.succ_le_succ h1) hd (st.seeds.nodeAt (j + 1) hd x)).dom.card =
      P.waitCap (j + 1) → best ≤ j
  coll : ∀ j y, j ≤ m → y ∈ P.paddedDom d → SameNodeId st.seeds x y j →
    storeLvl y ≤ m → best ≤ j

private theorem InsBestOk.step {P : TreeSchedule}
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    {x : Fin P.paddedUniv} {lim m best b3 : ℕ} (h1m : 1 ≤ m) (hm : m < P.depth)
    (hwfp : st.WellFormedPadded scheme d storeLvl)
    (hok : InsBestOk st d storeLvl x lim m best)
    (hb3 : InsBestBound st d x lim b3) (hle : b3 ≤ best)
    (hcap : (st.nodeWait (m + 1) (Nat.succ_le_succ h1m) hm
      (st.seeds.nodeAt (m + 1) hm x)).dom.card = P.waitCap (m + 1) → b3 ≤ m)
    (hwlk : (st.nodeWait (m + 1) (Nat.succ_le_succ h1m) hm
      (st.seeds.nodeAt (m + 1) hm x)).lookup
        (st.seeds.idAt (m + 1) (Nat.succ_pos m) hm x) ≠ none → b3 ≤ m + 1)
    (hstore : ∀ j y, j ≤ m + 1 → y ∈ P.paddedDom d → SameNodeId st.seeds x y j →
      storeLvl y = m + 1 → b3 ≤ j) :
    InsBestOk st d storeLvl x lim (m + 1) b3 := by
  refine ⟨hb3, fun j h1 hj hd hc => ?_, fun j y hjm hy hs hsl => ?_⟩
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
    · exact hle.trans (hok.wait_cap j h1 hlt hd hc)
    · exact hcap hc
  · rcases Nat.lt_or_eq_of_le hsl with hsl_lt | hsl_eq
    · rcases Nat.lt_or_eq_of_le hjm with hj_lt | rfl
      · exact hle.trans (hok.coll j y (Nat.le_of_lt_succ hj_lt) hy hs (Nat.le_of_lt_succ hsl_lt))
      · obtain ⟨_, _, hn, hi⟩ := hs
        refine hwlk ?_
        rw [← hi, hwfp.wait_lookup_eq (m + 1) (Nat.succ_le_succ h1m) hm _ y
          (mem_activeAt_iff.mpr ⟨hy, hn⟩) hsl_lt]
        exact Option.some_ne_none _
    · exact hstore j y hjm hy hs hsl_eq

private structure IsMinInsBad {P : TreeSchedule} (st : P.TreeState) (d : P.PaddedDict)
    (x : Fin P.paddedUniv) (lim : ℕ) : Prop where
  one_le : 1 ≤ lim
  le_sent : lim ≤ P.depth + 1
  min_below : ∀ j < lim, ¬ InsBadAt st d x j
  bad_of_le : lim ≤ P.depth → InsBadAt st d x lim

private theorem insPost_of_lim {U V n R p_min q_min p_max q_max w base padCard lim : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {d : (canonicalSchedule h).PaddedDict}
    {storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ} {s s' : Memory.State}
    {x : Fin (canonicalSchedule h).paddedUniv}
    (hpost : CanonicalCoordPost h w base padCard scheme st s () () s')
    (hwfp : st.WellFormedPadded scheme d storeLvl)
    (hfresh : x ∉ (canonicalSchedule h).paddedDom d)
    (hvb : (canonicalSchedule h).nLow 0 ≤
        (Insert.insert x ((canonicalSchedule h).paddedDom d)).card ∧
      (Insert.insert x ((canonicalSchedule h).paddedDom d)).card ≤ (canonicalSchedule h).nHigh 0)
    (hgood0 : ¬ hasBadSeedOn st.seeds (Insert.insert x ((canonicalSchedule h).paddedDom d)) 0)
    (hlim : IsMinInsBad st d x lim) :
    PathCheckPost h w base padCard scheme st (Insert.insert x ((canonicalSchedule h).paddedDom d))
      s lim s' := by
  have hbelow : ∀ j < lim,
      ¬ hasBadSeedOn st.seeds (Insert.insert x ((canonicalSchedule h).paddedDom d)) j := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj hb
      rcases Nat.eq_zero_or_pos j with rfl | h1j
      · exact hgood0 hb
      · have hjd : j ≤ (canonicalSchedule h).depth := Nat.le_of_lt_succ (hj.trans_le hlim.le_sent)
        exact hlim.min_below j hj ⟨h1j, hjd, (hasBadSeedOn_insert_pos_iff hwfp hfresh h1j hjd
          (fun i hi => ih i hi (hi.trans hj))).mp hb⟩
  exact PathCheckPost.of_min_bad hpost hvb hlim.le_sent
    (fun hlt => match hlim.bad_of_le (Nat.le_of_lt_succ hlt) with
      | ⟨h1, hd, hb⟩ => (hasBadSeedOn_insert_pos_iff hwfp hfresh h1 hd hbelow).mpr hb) hbelow

private def insWalkPot (P : TreeSchedule) (lim k : ℕ) : ℕ :=
  (P.depth + 1 - max lim (k + 2)) * ((P.depth + 1 - lim) * (maxEdgeCost P + 100))

private theorem insWalkPot_step {P : TreeSchedule} {lim k ct : ℕ}
    (hk : k + 1 < P.depth) (h0 : k + 2 < lim → ct = 0)
    (hle : ct ≤ (k + 2 - lim + 1) * (maxEdgeCost P + 100)) :
    ct + insWalkPot P lim (k + 1) ≤ insWalkPot P lim k := by
  rcases le_or_gt lim (k + 2) with hlim | hgt
  · dsimp only [insWalkPot]
    rw [max_eq_right hlim, max_eq_right (show lim ≤ k + 1 + 2 by omega)]
    have hw : (k + 2 - lim + 1) * (maxEdgeCost P + 100) ≤
        (P.depth + 1 - lim) * (maxEdgeCost P + 100) := Nat.mul_le_mul_right _ (by omega)
    have hlt : P.depth + 1 - (k + 1 + 2) < P.depth + 1 - (k + 2) := by omega
    stride_omega
  · rw [h0 hgt, Nat.zero_add]
    exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (max_le_max_left lim (Nat.le_succ _)) _)

private theorem ins_total_cost_le {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) {c₀ tail res : ℕ}
    (hc₀ : c₀ ≤ maxEdgeCost (canonicalSchedule h))
    (htail : tail ≤ 270 + (insWalkPot (canonicalSchedule h) res 0 +
      (maxEdgeCost (canonicalSchedule h) + 310) * ((canonicalSchedule h).depth - 1)))
    (hres : res = 0 → tail = 0) :
    96 + c₀ + (2 + tail) ≤ checkInsertPathGoodCost (canonicalSchedule h) res := by
  let P := canonicalSchedule h
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hmul : P.depth * (maxEdgeCost P + 310) =
      (maxEdgeCost P + 310) * (P.depth - 1) + (maxEdgeCost P + 310) := by
    rw [Nat.mul_comm (maxEdgeCost P + 310), ← Nat.add_one_mul, Nat.sub_add_cancel h1d]
  dsimp only [checkInsertPathGoodCost]
  dsimp only [P] at hmul
  rw [hmul]
  by_cases h0 : res = 0
  · rw [hres h0]
    omega
  · by_cases hle : res ≤ P.depth
    · rw [ite_eq_left (And.intro (Nat.one_le_iff_ne_zero.mpr h0) hle)]
      have hsub : P.depth + 1 - res = P.depth - res + 1 := by omega
      have hpot : insWalkPot P res 0 ≤ P.nFloor res * (maxEdgeCost P + 100) := by
        dsimp only [insWalkPot]
        rw [← Nat.mul_assoc]
        refine Nat.mul_le_mul_right _ ?_
        have h1 := Nat.sub_le_sub_left (le_max_left res 2) (P.depth + 1)
        exact ((Nat.mul_le_mul_right (P.depth + 1 - res) h1).trans_eq
          (by rw [hsub, ← Nat.pow_two])).trans (sq_diff_le_nFloor h hle)
      dsimp only [P] at hpot
      exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left hc₀ 96)
        (Nat.add_le_add_left htail 2)) (by omega)
    · have hzero : insWalkPot P res 0 = 0 := by
        dsimp only [insWalkPot]
        rw [Nat.sub_eq_zero_of_le (show P.depth + 1 ≤ res from Nat.lt_of_not_ge hle),
          Nat.zero_mul, Nat.mul_zero]
      rw [hzero] at htail
      omega

/-! ## Section 3: Step and Top-Level Canonical Specifications -/

private theorem insCheckWait_spec
    {U V n R p_min q_min p_max q_max w base padCard m lim best : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {d : (canonicalSchedule h).PaddedDict}
    {storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ} {s : Memory.State}
    {x : Fin (canonicalSchedule h).paddedUniv}
    (hU : U ≤ 2 ^ w) (hfd : Fits w ((canonicalSchedule h).depth + 1))
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (hwfp : st.WellFormedPadded scheme d storeLvl)
    (h1m : 1 ≤ m) (hm : m < (canonicalSchedule h).depth)
    (hmin : ∀ j < lim, ¬ InsBadAt st d x j) (hb : InsBestBound st d x lim best) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let cn := st.seeds.levelCoordEquiv (m + 1) (Nat.succ_pos m) hm x
    let wl := st.nodeWait (m + 1) (Nat.succ_le_succ h1m) hm (st.seeds.nodeAt (m + 1) hm x)
    ∃ b2,
      InsCheckWaitPre w (⟨nodeSubEnvOf tl, m, cn.node.val, cn.id.val⟩, best) s ∧
      Memory.FramedTriple w s
        (insCheckWaitGenProg (⟨nodeSubEnvOf tl, m, cn.node.val, cn.id.val⟩, best))
        152 ∅ (fun r t => r = b2 ∧ t = s) ∧
      InsBestBound st d x lim b2 ∧ b2 ≤ best ∧
      (wl.dom.card = P.waitCap (m + 1) → b2 ≤ m) ∧
      (wl.lookup (st.seeds.idAt (m + 1) (Nat.succ_pos m) hm x) ≠ none → b2 ≤ m + 1) := by
  intro P tl cn wl
  have h2 := Nat.succ_le_succ h1m
  have hrdy := canonical_seedEvalReady_forest h hU hfr hrep.clmulRep
  obtain ⟨bp, bs, bv, bm, br, bb⟩ := buildNodeWaitEnv_canonical_spec hU hfr hrep h2 hm cn.node
  have hbd := bb.trans ((Nat.le_add_right _ _).trans_lt (canonical_workTmpHdr_bounds h).1)
  have hwr := hrep.waitRep (m + 1) h2 hm cn.node
  obtain ⟨hrbp, hrbb⟩ := canonical_bit_read h hU hfr hwr.cntBits_le_w
    ((Nat.le_add_right _ _).trans_lt (hbd.trans (canonical_workTmpHdr_bounds h).2))
  have hwl := waitLookup_framedTriple (w := w)
    (e := nodeWaitEnv P w tl.mm.streamBase (m + 1) cn.node.val) rfl hwr hbd hrdy.hfr_st cn.id
  have hcn : cn.node = st.seeds.nodeAt (m + 1) hm x :=
    st.seeds.levelCoordEquiv_node (Nat.succ_pos m) hm x
  have hcnt : readBitsAt tl.mm.streamBase
      (nodeWaitEnv P w tl.mm.streamBase (m + 1) cn.node.val).waitBitOff
      (nodeWaitEnv P w tl.mm.streamBase (m + 1) cn.node.val).cntBits w s.mem = wl.dom.card :=
    hwr.cnt_eq.trans ((WaitingList.card_dom _).symm.trans
      (congrArg (fun u => (st.nodeWait (m + 1) h2 hm u).dom.card) hcn))
  obtain ⟨hb1, hle1, hcap1⟩ := hb.update hmin (c := wl.dom.card = P.waitCap (m + 1)) (cand := m)
    fun hc => ⟨h1m, hm.le, Or.inr ⟨hm, hc⟩⟩
  obtain ⟨hb2, hle2, hlk2⟩ := hb1.update hmin (c := (wl.lookup cn.id).isSome = true) (cand := m + 1)
    fun hc => match Option.isSome_iff_exists.mp hc with
      | ⟨_, hl⟩ => match hwfp.exists_active_of_waitLookup_some h2 hm _ hl with
        | ⟨y, _, hya, _, _, hyi, _⟩ => ⟨Nat.succ_pos m, hm, Or.inl ⟨y, hya, hyi⟩⟩
  refine ⟨_, ?_, ?_, hb2, hle2.trans hle1, fun hc => hle2.trans (hcap1 hc),
    fun hne => hlk2 (Option.isSome_iff_ne_none.mpr hne)⟩
  · refine ⟨Nat.zero_lt_of_lt hrdy.h2bTri_lt, (Nat.le_succ_of_le hm).trans_lt hfd, bp, ?_, ?_⟩ <;>
      dsimp only <;>
      rw [show waitParamsOfSub (nodeSubEnvOf tl) = waitParamsOf (canonicalTreeLayout h w base)
        from rfl, br]
    exacts [hrbp, ⟨forestBitOffOf P, _, rfl, cn.id.isLt, hwr, hbd, hrdy.hfit_tb, hrdy.hfr_st⟩]
  · refine (FramedTriple.of_readOnly bv bs br bm.le).call_eq (c₂ := 8) (Set.empty_subset _)
      (hrbb (c₂ := 6) (hwl.call (c₂ := 0) (Set.empty_subset _) fun out t ⟨ht, hout⟩ _ => ?_))
    subst ht
    framed_triple_step
    refine ⟨?_, rfl⟩
    rw [hcnt]
    rw [show st.nodeWait (m + 1) h2 hm cn.node = wl from congrArg _ hcn] at hout
    dsimp only [nodeWaitEnv, P] at hout
    rcases hlk : wl.lookup cn.id with _ | v <;> rw [hlk] at hout <;>
      dsimp only at hout <;> subst hout
    · simp only [Option.isSome_none, Nat.zero_ne_one, Bool.false_eq_true, ↓reduceIte]
      rfl
    · simp only [Option.isSome_some, ↓reduceIte]
      rfl

private structure InsCheckInv {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base padCard : ℕ)
    (scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st : (canonicalSchedule h).TreeState) (d : (canonicalSchedule h).PaddedDict)
    (storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (x : Fin (canonicalSchedule h).paddedUniv) (lim : ℕ) (s₀ : Memory.State)
    (k : ℕ) (a : PathScanState) (t : Memory.State) : Prop where
  le_depth : k + 1 ≤ (canonicalSchedule h).depth
  level_eq : a.level = k + 1
  coord_eq : a.coord = coordWordAt st x (k + 1) (Nat.succ_pos k) le_depth
  post : CanonicalCoordPost h w base padCard scheme st s₀ () () t
  path_ok : InsPathOk h w base st.seeds x k t.mem
  best_ok : InsBestOk st d storeLvl x lim (k + 1) a.best

section Spec

variable {U V n R p_min q_min p_max q_max w base padCard : ℕ}
  {h : ValidRegime U V n R p_min q_min p_max q_max}
  {scheme : DynamicMatching.Scheme
    (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
    ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
  {st : (canonicalSchedule h).TreeState} {d : (canonicalSchedule h).PaddedDict}
  {storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ}

private theorem insCheckStep_of_tail
    {k lim lvl best : ℕ} {s₀ sm : Memory.State}
    {x : Fin (canonicalSchedule h).paddedUniv} {coord : LevelCoordWord}
    (hU : U ≤ 2 ^ w) (hV : V < 2 ^ w) (hfd : Fits w ((canonicalSchedule h).depth + 1))
    (hfr0 : base + totalSpaceWords h w ≤ s₀.frontier)
    (hwfp : st.WellFormedPadded scheme d storeLvl)
    (hmin : ∀ j < lim, ¬ InsBadAt st d x j)
    (hk_lt : k + 1 < (canonicalSchedule h).depth)
    (hinv : InsCheckInv h w base padCard scheme st d storeLvl x lim s₀ k ⟨lvl, coord, best⟩ sm)
    {o : Option (Fin ((canonicalSchedule h).quotUniv (k + 2)) ×
      Fin (canonicalSchedule h).valBound)}
    (hq : st.nodeQuery scheme (k + 2) (Nat.succ_pos (k + 1)) hk_lt
      (st.seeds.nodeAt (k + 2) hk_lt x)
      (st.seeds.idAt (k + 2) (Nat.succ_pos (k + 1)) hk_lt x) = o)
    (htail :
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w base
      let cn := st.seeds.levelCoordEquiv (k + 2) (Nat.succ_pos (k + 1)) hk_lt x
      let wl := st.nodeWait (k + 2) (Nat.succ_le_succ (Nat.succ_pos k)) hk_lt
        (st.seeds.nodeAt (k + 2) hk_lt x)
      let nq := nodeQueryResultOf o
      ∀ s₄ b2,
        CanonicalCoordPost h w base padCard scheme st s₀ () () s₄ →
        InsPathOk h w base st.seeds x (k + 1) s₄.mem →
        InsBestBound st d x lim b2 → b2 ≤ best →
        (wl.dom.card = P.waitCap (k + 2) → b2 ≤ k + 1) →
        (wl.lookup (st.seeds.idAt (k + 2) (Nat.succ_pos (k + 1)) hk_lt x) ≠ none →
          b2 ≤ k + 2) →
        (nq.found = 1 → CollWalkPre w ⟨subQueryEnvOf tl, k + 2,
          ⟨cn.node.val, cn.id.val, nq.quot⟩⟩ s₄) ∧
        ∃ ct, ct + insWalkPot P lim (k + 1) ≤ insWalkPot P lim k ∧
          Memory.FramedTriple w s₄ (if nq.found = 1 then do
              let cw ← collWalkGenProg ⟨subQueryEnvOf tl, k + 2,
                ⟨cn.node.val, cn.id.val, nq.quot⟩⟩
              pure ⟨k + 2, ⟨cn.node.val, cn.id.val, cn.quot.val⟩, if cw < b2 then cw else b2⟩
            else pure ⟨k + 2, ⟨cn.node.val, cn.id.val, cn.quot.val⟩, b2⟩)
            ct (queryModSet h w base)
            (InsCheckInv h w base padCard scheme st d storeLvl x lim s₀ (k + 1))) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    InsCheckStepPre w (subQueryEnvOf tl, ⟨lvl, coord, best⟩) sm ∧
    ∃ c', c' + insWalkPot P lim (k + 1) ≤ insWalkPot P lim k + (maxEdgeCost P + 310) ∧
      Memory.FramedTriple w sm (insCheckStepGenProg (subQueryEnvOf tl, ⟨lvl, coord, best⟩))
        c' (queryModSet h w base)
        (InsCheckInv h w base padCard scheme st d storeLvl x lim s₀ (k + 1)) := by
  intro P tl
  dsimp only [P]
  obtain ⟨_, rfl, rfl, hpost, hpath, hok⟩ := hinv
  dsimp only at hok
  have h1 : 1 ≤ k + 1 := Nat.succ_pos k
  have h2 : 2 ≤ k + 2 := Nat.le_add_left 2 k
  let cn := st.seeds.levelCoordEquiv (k + 2) (Nat.succ_pos (k + 1)) hk_lt x
  have hfrm := hfr0.trans_eq hpost.frontier_eq.symm
  obtain ⟨hwp_p, hwp_ft⟩ := insWritePathPair_spec hU hfrm hpost.wf hpost.rep x h1 hk_lt.le hpath
  obtain ⟨_, s₁, _, hs1, hwp_eq, _, hp1, hpath1⟩ := hwp_ft.exists_eq
  have hfr1 := hfrm.trans_eq hp1.frontier_eq.symm
  obtain ⟨hsf_p, hsf_ft, _⟩ := canonical_step_fwd hU hfr1 hp1.wf hp1.rep h1 hk_lt x
  obtain ⟨_, s₂, hsr, hs2, hsf_eq, hmod2, ⟨rfl, hfr2', hw2, hr2, hpt2⟩⟩ := hsf_ft.exists_eq
  have hfr2 := hfr1.trans_eq hfr2'.symm
  obtain ⟨b2, hws_p, hws_eq, hb2, hle2, hcap2, hlk2⟩ :=
    insCheckWait_spec hU hfd hfr2 hr2 hwfp h1 hk_lt hmin hok.bound
  obtain ⟨_, _, _, _, hs3⟩ := framedTriple_iff_realization.mp hws_eq
  obtain ⟨hnq_p, hnq_ft⟩ := nodeQuerySub_spec hU hV hfr2 hw2 hr2 h2 hk_lt cn.node cn.id
  have hq' : st.nodeQuery scheme (k + 2) (Nat.one_le_of_lt h2) hk_lt cn.node cn.id = o :=
    (congrArg (fun u => st.nodeQuery scheme (k + 2) (Nat.one_le_of_lt h2) hk_lt u cn.id)
      (st.seeds.levelCoordEquiv_node (Nat.succ_pos (k + 1)) hk_lt x)).trans hq
  rw [hq'] at hnq_ft
  obtain ⟨_, s₄, hnr, hs4, hnq_eq, _, ⟨rfl, hfr4', hw4, hr4, hpt4⟩⟩ := hnq_ft.exists_eq
  have hp04 : CanonicalCoordPost h w base padCard scheme st s₀ () () s₄ :=
    ((hpost.trans hp1).trans (e₂ := ()) (r₂ := ()) ⟨rfl, hfr2', hw2, hr2, hpt2⟩).trans
      ⟨rfl, hfr4', hw4, hr4, hpt4⟩
  have hpath4 := (hpath1.of_scratch_modifies hU hfr1 hmod2).of_read_ge_workPath
    (mem' := s₄.mem) fun _ _ hlo => by
      rw [← hs4]
      exact readBitsAt_nodeQuerySub_of_ge_workPath hU hV hfr2 hw2 hr2 h2 hk_lt cn.node cn.id hlo
  obtain ⟨hwalk_p, ct, hct, htail_ft⟩ := htail s₄ b2 hp04 hpath4 hb2 hle2 hcap2 hlk2
  have hedge := edgeCost_le_maxEdgeCost (canonicalSchedule h) hk_lt
  refine ⟨?_, maxEdgeCost (canonicalSchedule h) + 310 + ct, by omega, ?_⟩
  · refine ⟨hwp_p, ?_, ?_, ?_, ?_⟩ <;> dsimp only [coordWordAt] <;>
      rw [show (subQueryEnvOf tl).ns = nodeSubEnvOf (canonicalTreeLayout h w base) from rfl, hs1]
    · exact hsf_p
    · rw [hsr, hs2]
      exact hws_p
    · rw [hsr, hs2, hs3]
      exact hnq_p
    · rw [hsr, hs2, hs3, hnr, hs4]
      exact hwalk_p
  · refine FramedTriple.mono (hQ := fun _ _ => id)
      (hwp_eq.call_eq Set.subset_union_right
        (hsf_eq.call_eq (c₂ := 152 + (54 + ct)) Set.subset_union_left ?_)) (by omega)
    dsimp only [subQueryEnvOf, tl]
    framed_triple_step
    exact hnq_eq.call_eq Set.subset_union_right htail_ft

private theorem insCheckStep_spec
    {k lim lvl best : ℕ} {s₀ sm : Memory.State}
    {x : Fin (canonicalSchedule h).paddedUniv} {coord : LevelCoordWord}
    (hU : U ≤ 2 ^ w) (hV : V < 2 ^ w) (hfd : Fits w ((canonicalSchedule h).depth + 1))
    (hfr0 : base + totalSpaceWords h w ≤ s₀.frontier)
    (hwfp : st.WellFormedPadded scheme d storeLvl)
    (hlim1 : 1 ≤ lim) (hmin : ∀ j < lim, ¬ InsBadAt st d x j)
    (hk_lt : k + 1 < (canonicalSchedule h).depth)
    (hinv : InsCheckInv h w base padCard scheme st d storeLvl x lim s₀ k ⟨lvl, coord, best⟩ sm) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    InsCheckStepPre w (subQueryEnvOf tl, ⟨lvl, coord, best⟩) sm ∧
    ∃ c', c' + insWalkPot P lim (k + 1) ≤ insWalkPot P lim k + (maxEdgeCost P + 310) ∧
      Memory.FramedTriple w sm (insCheckStepGenProg (subQueryEnvOf tl, ⟨lvl, coord, best⟩))
        c' (queryModSet h w base)
        (InsCheckInv h w base padCard scheme st d storeLvl x lim s₀ (k + 1)) := by
  let cn := st.seeds.levelCoordEquiv (k + 2) (Nat.succ_pos (k + 1)) hk_lt x
  rcases hq : st.nodeQuery scheme (k + 2) (Nat.succ_pos (k + 1)) hk_lt
      (st.seeds.nodeAt (k + 2) hk_lt x) (st.seeds.idAt (k + 2) (Nat.succ_pos (k + 1)) hk_lt x) with
    _ | ⟨qY, vY⟩
  · refine insCheckStep_of_tail hU hV hfd hfr0 hwfp hmin hk_lt hinv hq
      fun _ _ hp04 hpath4 hb2 hle2 hcap2 hlk2 => ⟨fun h0 => absurd h0 Nat.zero_ne_one, 0,
        insWalkPot_step hk_lt (fun _ => rfl) (Nat.zero_le _), ?_⟩
    simp only [nodeQueryResultOf, Nat.zero_ne_one, ↓reduceIte]
    exact FramedTriple.pure ⟨hk_lt, rfl, rfl, hp04, hpath4, hinv.best_ok.step (Nat.succ_pos k) hk_lt
      hwfp hb2 hle2 hcap2 hlk2 fun _ _ hj hy hs hsl => absurd hsl
        (not_stored_coll_of_nodeQuery_none hwfp (Nat.succ_pos _) hk_lt hq hy (hs.mono_up hj hk_lt))⟩
  · refine insCheckStep_of_tail hU hV hfd hfr0 hwfp hmin hk_lt hinv hq
      fun _ _ hp04 hpath4 hb2 hle2 hcap2 hlk2 => ?_
    obtain ⟨y, hya, _, _, hyi, hyq⟩ :=
      hwfp.exists_active_of_nodeQuery_some (Nat.succ_pos _) hk_lt _ hq
    obtain ⟨hy_in, hy_n⟩ := mem_activeAt_iff.mp hya
    have hsm : SameNodeId st.seeds x y (k + 2) := ⟨Nat.succ_pos _, hk_lt, hy_n, hyi⟩
    have hnb (j : ℕ) (hj : j < lim) (hs : SameNodeId st.seeds x y j) :=
      hmin j hj (insBadAt_of_same hy_in hs)
    have hlimk : lim ≤ k + 2 := Nat.le_of_not_lt fun hlt => hnb _ hlt hsm
    have hfr4 := hfr0.trans_eq hp04.frontier_eq.symm
    obtain ⟨hcw_p, hcw_ft⟩ := collWalk_spec hU hfr4 hp04.wf hp04.rep hk_lt hlim1 hlimk hpath4
      hsm hnb (coord := ⟨cn.node.val, cn.id.val, qY.val⟩) (by
        dsimp only [coordWordAt, cn]
        rw [st.seeds.levelCoordEquiv_node (Nat.succ_pos (k + 1)) hk_lt x,
          st.seeds.levelCoordEquiv_node (hlim1.trans hlimk) hk_lt y, hy_n, ← hyq]
        exact congrArg (fun i => LevelCoordWord.mk _ i _) (congrArg Fin.val hyi.symm))
    refine ⟨fun _ => hcw_p, _,
      insWalkPot_step hk_lt (fun hgt => absurd hlimk (Nat.not_le_of_lt hgt)) le_rfl, ?_⟩
    simp only [nodeQueryResultOf, ↓reduceIte]
    refine hcw_ft.call (c₂ := 0) Set.subset_union_left fun _ _ ⟨hpc, _, _, hsc, hmc⟩ hmodc => ?_
    obtain ⟨hb3, hle3, hlcw⟩ := hb2.min_of_bad hmin (insBadAt_of_same hy_in hsc)
    refine FramedTriple.pure ⟨hk_lt, rfl, rfl, hp04.trans hpc,
      hpath4.of_scratch_modifies hU hfr4 hmodc,
      hinv.best_ok.step (Nat.succ_pos k) hk_lt hwfp hb3 (hle3.trans hle2)
        (fun hc => hle3.trans (hcap2 hc)) (fun hl => hle3.trans (hlk2 hl))
        fun j _ hj hy' hs' _ => ?_⟩
    obtain ⟨_, _, hn', hi'⟩ := hs'.mono_up hj hk_lt
    have hyeq := st.seeds.injOn_idAt_activeAt hwfp.goodSeeds (Nat.succ_pos _) hk_lt _
      (mem_activeAt_iff.mpr ⟨hy', hn'⟩) hya (hi'.trans hyi.symm)
    exact hlcw.trans (Nat.le_of_not_lt fun hlt => hmc j hlt (hyeq ▸ hs'))

private theorem checkIns_of_tail
    {tag idx : ℕ} {s : Memory.State}
    (hfitU : Fits w U) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s) (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (hwfp : st.WellFormedPadded scheme d storeLvl)
    (x : Fin (canonicalSchedule h).paddedUniv)
    (hx_key : (tag = 0 ∧ idx < U ∧ x.val = idx) ∨ (tag = 1 ∧ idx < n ∧ x.val = U + idx))
    (hhi0 : (Insert.insert x ((canonicalSchedule h).paddedDom d)).card ≤
      (canonicalSchedule h).nHigh 0)
    (htail :
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w base
      let h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
      let c1 := st.seeds.levelCoordEquiv 1 le_rfl h1d x
      ∀ s₁,
        let rc := readBitsAt tl.mm.streamBase (tl.fe.forestBitOff + 2 * c1.node.val * tl.fe.ptrBits)
          tl.fe.ptrBits w s₁.mem
        let pq := rootQueryGenProg (tl.fe, (c1.node.val, c1.id.val))
        CanonicalCoordPost h w base padCard scheme st s () () s₁ →
        base + totalSpaceWords h w ≤ s₁.frontier →
        Fits w (P.depth + 1) →
        (P.nLow 0 ≤ (Insert.insert x (P.paddedDom d)).card ∧
          (Insert.insert x (P.paddedDom d)).card ≤ P.nHigh 0) →
        rc = (st.roots (st.seeds.nodeAt 1 h1d x)).table.tableMeta.dom.card →
        ∃ lim tail,
          tail ≤ 270 + (insWalkPot P lim 0 + (maxEdgeCost P + 310) * (P.depth - 1)) ∧
          (lim = 0 → tail = 0) ∧
          (rc ≠ P.tableCap 1 → RootPointOpPre w (tl.fe, (c1.node.val, c1.id.val)) s₁) ∧
          (rc ≠ P.tableCap 1 → ((Memory.spec 0).clientResult s₁ pq).hitFlag ≠ 1 →
            iterationSafe insCheckStepGenProg InsCheckStepPre w (subQueryEnvOf tl) (P.depth - 1)
              ⟨1, ⟨c1.node.val, c1.id.val, c1.quot.val⟩, P.depth + 1⟩
              ((Memory.spec 0).clientState s₁ pq)) ∧
          Memory.FramedTriple w s₁ (if rc = P.tableCap 1 then pure 0 else do
              let rq ← pq
              if rq.hitFlag = 1 then pure 1 else do
                let res ← insCheckLoopGenProg
                  ((subQueryEnvOf tl, ⟨1, ⟨c1.node.val, c1.id.val, c1.quot.val⟩, P.depth + 1⟩),
                    P.depth - 1)
                pure res.best)
            tail (queryModSet h w base)
            (fun r t => r = lim ∧ PathCheckPost h w base padCard scheme st
              (Insert.insert x (P.paddedDom d)) s r t)) :
    let P := canonicalSchedule h
    let arg : InsCheckArgs := ⟨queryEnvOf (canonicalTreeLayout h w base), tag, idx⟩
    let prog := checkInsertPathGoodGenProg arg
    CheckInsertPathGoodPre w arg s ∧
    Memory.FramedTriple w s prog
      (checkInsertPathGoodCost P ((Memory.spec 0).clientResult s prog))
      (queryModSet h w base)
      (PathCheckPost h w base padCard scheme st (Insert.insert x (P.paddedDom d)) s) := by
  intro P arg prog
  let tl := canonicalTreeLayout h w base
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have ⟨hS_lo, _⟩ := hwfp.goodSeeds.1
  let c1 := st.seeds.levelCoordEquiv 1 le_rfl h1d x
  obtain ⟨hrp, hrft⟩ := routeKeyToCoordOne_spec hfitU hfr hwf hrep x hx_key
  obtain ⟨_, s₁, hrr, hrs, hr_eq, _, rfl, hrfr, hrwf, hr1, hrpot⟩ := hrft.exists_eq
  have hfr1 := hfr.trans_eq hrfr.symm
  obtain ⟨hp1, hpw, hfd, hlt, hfit⟩ := canonical_rootCount_bounds (base := base) h hfitU.le c1.node
  obtain ⟨hrbp, hrbb⟩ := canonical_bit_read h hfitU.le hfr1 hpw hlt
  have hrc := (hr1.rootRep.count_eq_card_dom c1.node).trans (congrArg
    (fun u => (st.roots u).table.tableMeta.dom.card) (st.seeds.levelCoordEquiv_node le_rfl h1d x))
  obtain ⟨lim, tail, htle, htz, hroot_p, hloop_p, htail_ft⟩ := htail s₁
    ⟨rfl, hrfr, hrwf, hr1, hrpot⟩ hfr1 hfd
    ⟨hS_lo.trans (Finset.card_le_card (Finset.subset_insert _ _)), hhi0⟩ hrc
  have hft : Memory.FramedTriple w s prog (checkInsertPathGoodCost P lim) (queryModSet h w base)
      (fun r t => r = lim ∧ PathCheckPost h w base padCard scheme st
        (Insert.insert x (P.paddedDom d)) s r t) :=
    FramedTriple.mono (hQ := fun _ _ => id)
      (hr_eq.call_eq Set.subset_union_left (hrbb htail_ft))
      (ins_total_cost_le h (edgeCost_le_maxEdgeCost P h1d) htle htz)
  obtain ⟨_, _, _, hres, _⟩ := framedTriple_iff_realization.mp hft
  refine ⟨?_, ?_⟩
  · refine ⟨h1d, hp1, hfd, hrp, ?_, ?_, ?_, ?_⟩ <;> dsimp only [arg] <;>
      rw [show (queryEnvOf (canonicalTreeLayout h w base)).routeZeroEnv =
        routeZeroEnvOf (canonicalTreeLayout h w base) from rfl, hrr]
    · exact hfit
    · exact hrs.symm.subst (motive := BitAccessPre w _) hrbp
    · rw [hrs]
      exact hroot_p
    · rw [hrs]
      exact hloop_p
  · rw [hres]
    exact hft.mono le_rfl fun _ _ hq => hq.2

private theorem checkIns_of_rootQuery
    {tag idx : ℕ} {s : Memory.State}
    (hfitU : Fits w U) (hV : V ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s) (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (hwfp : st.WellFormedPadded scheme d storeLvl)
    (x : Fin (canonicalSchedule h).paddedUniv)
    (hx_key : (tag = 0 ∧ idx < U ∧ x.val = idx) ∨ (tag = 1 ∧ idx < n ∧ x.val = U + idx))
    (hfresh : x ∉ (canonicalSchedule h).paddedDom d)
    (hhi0 : (Insert.insert x ((canonicalSchedule h).paddedDom d)).card ≤
      (canonicalSchedule h).nHigh 0)
    (hrc_ne : (st.roots (st.seeds.nodeAt 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth)
      x)).table.tableMeta.dom.card ≠ (canonicalSchedule h).tableCap 1)
    {o : Option (Fin ((canonicalSchedule h).quotUniv 1) × Fin (canonicalSchedule h).valBound)}
    (hq :
      let h1d : 1 ≤ (canonicalSchedule h).depth :=
        Nat.one_le_of_lt (canonicalSchedule h).two_le_depth
      st.nodeQuery scheme 1 le_rfl h1d (st.seeds.nodeAt 1 h1d x)
        (st.seeds.idAt 1 le_rfl h1d x) = o)
    (hk :
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w base
      let h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
      let c1 := st.seeds.levelCoordEquiv 1 le_rfl h1d x
      let rq : RootQueryResult := match o with
        | none => ⟨0, 0, 0⟩
        | some (q, v) => ⟨1, q.val, v.val⟩
      ∀ s₁,
        CanonicalCoordPost h w base padCard scheme st s () () s₁ →
        Fits w (P.depth + 1) →
        ∃ lim c₂,
          IsMinInsBad st d x lim ∧
          c₂ ≤ insWalkPot P lim 0 + (maxEdgeCost P + 310) * (P.depth - 1) ∧
          (rq.hitFlag ≠ 1 →
            iterationSafe insCheckStepGenProg InsCheckStepPre w (subQueryEnvOf tl) (P.depth - 1)
              ⟨1, ⟨c1.node.val, c1.id.val, c1.quot.val⟩, P.depth + 1⟩ s₁) ∧
          Memory.FramedTriple w s₁ (if rq.hitFlag = 1 then pure 1 else do
              let res ← insCheckLoopGenProg
                ((subQueryEnvOf tl, ⟨1, ⟨c1.node.val, c1.id.val, c1.quot.val⟩, P.depth + 1⟩),
                  P.depth - 1)
              pure res.best)
            c₂ (queryModSet h w base)
            (fun r t => r = lim ∧ CanonicalCoordPost h w base padCard scheme st s () () t)) :
    let P := canonicalSchedule h
    let arg : InsCheckArgs := ⟨queryEnvOf (canonicalTreeLayout h w base), tag, idx⟩
    let prog := checkInsertPathGoodGenProg arg
    CheckInsertPathGoodPre w arg s ∧
    Memory.FramedTriple w s prog
      (checkInsertPathGoodCost P ((Memory.spec 0).clientResult s prog))
      (queryModSet h w base)
      (PathCheckPost h w base padCard scheme st (Insert.insert x (P.paddedDom d)) s) := by
  have h1d : 1 ≤ (canonicalSchedule h).depth := Nat.one_le_of_lt (canonicalSchedule h).two_le_depth
  let c1 := st.seeds.levelCoordEquiv 1 le_rfl h1d x
  refine checkIns_of_tail hfitU hfr hwf hrep hwfp x hx_key hhi0 fun s₁ hp01 hfr1 hfd hvb hrc => ?_
  have hrc0 : _ ≠ (canonicalSchedule h).tableCap 1 := fun heq => hrc_ne (hrc.symm.trans heq)
  have hgood0 := fun hb => hrc_ne ((hasBadSeedOn_insert_zero_iff hwfp hfresh).mp hb)
  obtain ⟨hrq_p, _, _, _, _⟩ := canonical_rootQuery_probe hfitU.le hV hfr1 hp01.rep.rootRep hwfp x
  have hrq_ft := rootQueryGenProg_framedTriple
    (canonical_rootForestEnvValid h hfitU.le hV hfr1) hp01.rep.rootRep c1.node c1.id
  have hq1 : (st.roots c1.node).table.query c1.id = o := by
    dsimp only at hq
    rw [← hq, ← st.seeds.levelCoordEquiv_node le_rfl h1d x, TreeSchedule.TreeState.nodeQuery_one]
    rfl
  rw [hq1] at hrq_ft
  obtain ⟨_, _, hrqr, hrqs, hrq_eq, _, hs2, rfl⟩ := hrq_ft.exists_eq
  rw [hs2] at hrqs hrq_eq
  obtain ⟨lim, c₂, hlim, hc₂, hls, hk_ft⟩ := hk s₁ hp01 hfd
  refine ⟨lim, 270 + c₂, Nat.add_le_add_left hc₂ 270,
    fun h0 => absurd (hlim.one_le.trans_eq h0) (Nat.not_succ_le_zero 0), fun _ => hrq_p, ?_, ?_⟩
  · rw [hrqr, hrqs]
    rcases o with _ | ⟨_, _⟩ <;> exact fun _ => hls
  · rw [ite_eq_right hrc0]
    rcases o with _ | ⟨_, _⟩ <;>
      exact hrq_eq.call_eq (Set.empty_subset _) (hk_ft.mono le_rfl fun _ _ ⟨hr, hp⟩ => by
        rw [hr]
        exact ⟨rfl, insPost_of_lim hp hwfp hfresh hvb hgood0 hlim⟩)

end Spec

/-- Canonical `CheckInsertPathGoodPre` and `Memory.FramedTriple` specification for
`checkInsertPathGoodGenProg` ([LiLiangYuZhou2024, Sections 5.3 and 5.5]): for a fresh internal key
`x ∉ P.paddedDom d` (`tag = 0` for real key `idx < U`, or `tag = 1` for sentinel key `U + idx` with
`idx < n`) satisfying `(insert x (P.paddedDom d)).card ≤ P.nHigh 0`, returns `P.depth + 1` iff
`st.seeds.AllGoodSeeds (insert x (P.paddedDom d))` and otherwise the exact minimum failing level
`≤ P.depth`, under strict `Fits w U` and `V < 2 ^ w`, modifying only `queryModSet h w base` and
preserving `TreeMemRep` and `rootForestPot` in result-indexed cost
`checkInsertPathGoodCost P res`. -/
theorem checkInsertPathGood_spec
    {U V n R p_min q_min p_max q_max w base padCard tag idx : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {d : (canonicalSchedule h).PaddedDict}
    {storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ} {s : Memory.State}
    (hfitU : Fits w U) (hV : V < 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (hwfp : st.WellFormedPadded scheme d storeLvl)
    (x : Fin (canonicalSchedule h).paddedUniv)
    (hx_key : (tag = 0 ∧ idx < U ∧ x.val = idx) ∨ (tag = 1 ∧ idx < n ∧ x.val = U + idx))
    (hfresh : x ∉ (canonicalSchedule h).paddedDom d)
    (hhi0 : (Insert.insert x ((canonicalSchedule h).paddedDom d)).card ≤
      (canonicalSchedule h).nHigh 0) :
    let P := canonicalSchedule h
    let arg : InsCheckArgs := ⟨queryEnvOf (canonicalTreeLayout h w base), tag, idx⟩
    let prog := checkInsertPathGoodGenProg arg
    CheckInsertPathGoodPre w arg s ∧
    Memory.FramedTriple w s prog
      (checkInsertPathGoodCost P ((Memory.spec 0).clientResult s prog))
      (queryModSet h w base)
      (PathCheckPost h w base padCard scheme st (Insert.insert x (P.paddedDom d)) s) := by
  let P := canonicalSchedule h
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  let c1 := st.seeds.levelCoordEquiv 1 le_rfl h1d x
  by_cases hrc_eq : (st.roots (st.seeds.nodeAt 1 h1d x)).table.tableMeta.dom.card = P.tableCap 1
  · refine checkIns_of_tail hfitU hfr hwf hrep hwfp x hx_key hhi0 fun _ hp01 _ _ hvb hrc =>
      ⟨0, 0, Nat.zero_le _, fun _ => rfl, fun hne => absurd (hrc.trans hrc_eq) hne,
        fun hne => absurd (hrc.trans hrc_eq) hne, ?_⟩
    rw [ite_eq_left (hrc.trans hrc_eq)]
    exact FramedTriple.pure ⟨rfl, PathCheckPost.of_min_bad hp01 hvb (Nat.zero_le _)
      (fun _ => (hasBadSeedOn_insert_zero_iff hwfp hfresh).mpr hrc_eq) fun _ hj => nomatch hj⟩
  · rcases hq : st.nodeQuery scheme 1 le_rfl h1d (st.seeds.nodeAt 1 h1d x)
        (st.seeds.idAt 1 le_rfl h1d x) with _ | ⟨q1, v1⟩
    · refine checkIns_of_rootQuery hfitU hV.le hfr hwf hrep hwfp x hx_key hfresh hhi0 hrc_eq hq
        fun s₁ hp01 hfd => ?_
      obtain ⟨lim, hlim⟩ : ∃ lim, IsMinInsBad st d x lim := by
        classical
        exact (Classical.em (∃ j, InsBadAt st d x j)).elim
          (fun hex => match Nat.find_spec hex with
            | ⟨h1, hd, _⟩ => ⟨Nat.find hex, h1, Nat.le_succ_of_le hd,
                fun _ => Nat.find_min hex, fun _ => Nat.find_spec hex⟩)
          (fun hno => ⟨P.depth + 1, Nat.succ_pos _, le_rfl, fun j _ hb => hno ⟨j, hb⟩,
            fun h' => absurd h' (Nat.not_succ_le_self _)⟩)
      obtain ⟨hls, hlft⟩ := FramedTriple.iterate_potential (body := insCheckStepGenProg)
        (safe := InsCheckStepPre) (d := subQueryEnvOf (canonicalTreeLayout h w base))
        (n := P.depth - 1) (B := maxEdgeCost P + 310) (s := s₁)
        (a₀ := ⟨1, ⟨c1.node.val, c1.id.val, c1.quot.val⟩, P.depth + 1⟩)
        (insWalkPot P lim) (InsCheckInv h w base padCard scheme st d storeLvl x lim s)
        ⟨h1d, rfl, rfl, hp01, InsPathOk.zero h st.seeds x s₁.mem,
          ⟨⟨hlim.le_sent, le_rfl, fun h' => absurd h' (Nat.not_succ_le_self _)⟩,
            fun _ h1 hj => absurd (h1.trans_lt hj) (Nat.lt_irrefl 1),
            fun _ y hj hy hs hsl => absurd (le_antisymm hsl (hwfp.storeLvl_bounds y hy).1)
              (not_stored_coll_of_nodeQuery_none hwfp le_rfl h1d hq hy (hs.mono_up hj h1d))⟩⟩
        (fun _ hk ⟨_, _, _⟩ _ hi _ => insCheckStep_spec hfitU.le hV hfd hfr hwfp hlim.one_le
          hlim.min_below (Nat.add_lt_of_lt_sub hk) hi) fun _ _ hi _ => hi
      refine ⟨lim, _, hlim, le_rfl, fun _ => hls, ?_⟩
      simp only [Nat.zero_ne_one, ↓reduceIte]
      refine hlft.call (c₂ := 0) subset_rfl fun _ _ ⟨_, _, _, hpost', _, hok'⟩ _ => ?_
      rw [Nat.sub_add_cancel h1d] at hok'
      exact FramedTriple.pure ⟨le_antisymm ((le_or_gt lim P.depth).elim (fun hld =>
        match hlim.bad_of_le hld with
        | ⟨h1l, hdl, Or.inl ⟨y, hya, hyi⟩⟩ => (match mem_activeAt_iff.mp hya with
          | ⟨hyi', hyn⟩ =>
            hok'.coll lim y hdl hyi' ⟨h1l, hdl, hyn, hyi⟩ (hwfp.storeLvl_bounds y hyi').2)
        | ⟨h1l, _, Or.inr ⟨hltl, hwc⟩⟩ => hok'.wait_cap lim h1l hltl hltl hwc)
        (fun hgt => hok'.bound.le_sent.trans hgt)) hok'.bound.lim_le, hpost'⟩
    · obtain ⟨y, hya, _, _, hyi, _⟩ := hwfp.exists_active_of_nodeQuery_some le_rfl h1d _ hq
      refine checkIns_of_rootQuery hfitU hV.le hfr hwf hrep hwfp x hx_key hfresh hhi0 hrc_eq hq
        fun _ hp01 _ => ⟨1, 0, ⟨le_rfl, Nat.le_succ_of_le h1d,
          fun _ hj ⟨h1, _⟩ => absurd (h1.trans_lt hj) (Nat.lt_irrefl 1),
          fun _ => ⟨le_rfl, h1d, Or.inl ⟨y, hya, hyi⟩⟩⟩, Nat.zero_le _,
          fun hne => absurd rfl hne, ?_⟩
      simp only [↓reduceIte]
      exact FramedTriple.pure ⟨rfl, hp01⟩

/-! ## Section 4: Non-Vacuity Witness -/

/-- Canonical `ValidRegime` `Memory.Prog`-level witness (not a compiled native Word-RAM run, reusing
`Ops.exists_validRegime_three_le_depth`) certifying unconditionally that
`realizes_checkInsertPathGoodGen`, the `InsCheckArgs` encoding width (`62`),
`3 ≤ (canonicalSchedule h).depth`, `Fits w U`, `V < 2 ^ w`, and the zero-backward-walk fast-path
cost `checkInsertPathGoodCost P (P.depth + 1) = P.depth * (maxEdgeCost P + 310) + 58` hold with
concrete real and sentinel keys, and instantiating `checkInsertPathGood_spec` on both `tag = 0`
(`embedReal 0`) and `tag = 1` (`sentinelKey 0`). Because `CheckInsertPathGoodPre` requires
`RouteKeyToCoordOnePre` (and hence `EvalTrinomialPre` with `TrinomialParamsValid`, `ClmulTabRep`,
and encoded level-`0`/`1` `LevelDesc` rows, plus `RootPointOpPre` on the non-overflow branch), the
`CheckInsertPathGoodPre` and `checkInsertPathGood_spec` conclusions are conditional on a pre-state
satisfying the frontier bound, `Memory.WellFormed`, `TreeMemRep`, `WellFormedPadded`, freshness
`x ∉ P.paddedDom d`, and `(insert x (P.paddedDom d)).card ≤ P.nHigh 0`, since full `TreeMemRep`
initialization is not constructed in this module. -/
private example :
    Realizes .exact checkInsertPathGoodGenProg WordEncoding.encode WordEncoding.encode
      CheckInsertPathGoodPre (fun _ _ => 0) ∧
    WordEncoding.width InsCheckArgs = 62 ∧
    ∃ (U V n R w base : ℕ) (h : ValidRegime U V n R 1 1 1 1),
      let P := canonicalSchedule h
      let env := queryEnvOf (canonicalTreeLayout h w base)
      3 ≤ P.depth ∧ Fits w U ∧ V < 2 ^ w ∧
      checkInsertPathGoodCost P (P.depth + 1) = P.depth * (maxEdgeCost P + 310) + 58 ∧
      ∃ (zr zs : Fin P.paddedUniv),
        zr.val = 0 ∧ zs.val = U ∧
        ∀ scheme st d storeLvl padCard s,
          base + totalSpaceWords h w ≤ s.frontier → Memory.WellFormed w s →
          TreeMemRep h w base scheme st padCard s.mem →
          st.WellFormedPadded scheme d storeLvl →
          (zr ∉ P.paddedDom d → (Insert.insert zr (P.paddedDom d)).card ≤ P.nHigh 0 →
            let arg : InsCheckArgs := ⟨env, 0, 0⟩
            let prog := checkInsertPathGoodGenProg arg
            CheckInsertPathGoodPre w arg s ∧
            Memory.FramedTriple w s prog
              (checkInsertPathGoodCost P ((Memory.spec 0).clientResult s prog))
              (queryModSet h w base)
              (PathCheckPost h w base padCard scheme st (Insert.insert zr (P.paddedDom d)) s)) ∧
          (zs ∉ P.paddedDom d → (Insert.insert zs (P.paddedDom d)).card ≤ P.nHigh 0 →
            let arg : InsCheckArgs := ⟨env, 1, 0⟩
            let prog := checkInsertPathGoodGenProg arg
            CheckInsertPathGoodPre w arg s ∧
            Memory.FramedTriple w s prog
              (checkInsertPathGoodCost P ((Memory.spec 0).clientResult s prog))
              (queryModSet h w base)
              (PathCheckPost h w base padCard scheme st
                (Insert.insert zs (P.paddedDom d)) s)) := by
  obtain ⟨L, h, h3⟩ := exists_validRegime_three_le_depth
  have hfitU : Fits (2 * L + 1) (2 ^ (2 * L)) :=
    Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _)
  have hV : 2 < 2 ^ (2 * L + 1) :=
    (h.two_le_n.trans ((Nat.le_mul_of_pos_left _ Nat.two_pos).trans h.two_mul_n_le_univ)).trans_lt
      hfitU
  let P := canonicalSchedule h
  let zr : Fin P.paddedUniv :=
    P.embedReal ⟨0, (Nat.two_pow_pos (2 * L)).trans_eq (canonicalSchedule_univ h).symm⟩
  let zs : Fin P.paddedUniv :=
    P.sentinelKey ⟨0, (Nat.two_pow_pos L).trans_eq (canonicalSchedule_cap h).symm⟩
  have hfast : checkInsertPathGoodCost P (P.depth + 1) = P.depth * (maxEdgeCost P + 310) + 58 := by
    dsimp only [checkInsertPathGoodCost]
    have hnf : ¬ (1 ≤ P.depth + 1 ∧ P.depth + 1 ≤ P.depth) :=
      fun h => Nat.not_succ_le_self _ h.2
    rw [ite_eq_right hnf, Nat.add_zero]
  exact ⟨realizes_checkInsertPathGoodGen, rfl,
    2 ^ (2 * L), 2, 2 ^ L, 2 ^ L, 2 * L + 1, 0, h, h3, hfitU, hV, hfast, zr, zs, rfl,
    canonicalSchedule_univ h, fun _ _ _ _ _ _ hfr hwf hrep hwfp =>
      ⟨checkInsertPathGood_spec hfitU hV hfr hwf hrep hwfp zr
          (Or.inl ⟨rfl, Nat.two_pow_pos _, rfl⟩),
        checkInsertPathGood_spec hfitU hV hfr hwf hrep hwfp zs
          (Or.inr ⟨rfl, Nat.two_pow_pos _, canonicalSchedule_univ h⟩)⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PathCheck

end
