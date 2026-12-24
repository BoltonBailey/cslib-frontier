/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.NodeQuery
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Query
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.Tactic.Realize

/-!
# Top-Level Deterministic `O(1)` Worst-Case Query Program (`Ops.Query`)

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Sections 5.3 and 5.6). Composes `Ops.RouteZero`, `Ops.StepCoord`, `RootStorage.Query`,
`Ops.NodeQuery`, and `DfsProbe` into the top-level deterministic worst-case `O(1)` Word-RAM
dictionary lookup `queryRealGenProg`:

1. **Flat query environment, argument, and result records (`QueryResult`, `DfsExtra`,
   `SubQueryEnv`, `QueryCoordOneEnv`, `QueryEnv`, `QueryRealArgs`)**: named `word_enc_structure`
   records with `WordEncoding` instances and layout projections from `TreeLayout`, avoiding nested
   positional tuples.
2. **External deterministic dictionary query (`queryRealGenProg`, `QueryRealPre`,
   `realizes_queryRealGen`, `queryReal_spec`)**: routes external key `u : Fin U` via
   `routeKeyToCoordOneGenProg`, probes the level-1 root storage forest, level-2 node storage, and
   level-3 DFS lookup table (`3 ≤ depth`) in worst-case cost `≤ queryRealCost P`, preserving
   `TreeMemRep` and `rootForestPot` with modifies confined to `queryModSet h w base`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.QueryResult`,
  `encQueryResult`, `queryResultOf`: `2`-word dictionary query result `(found, val)` and encoder.
* `DfsExtra`, `encDfsExtra`, `dfsExtraOf`, `SubQueryEnv`, `encSubQueryEnv`, `subQueryEnvOf`,
  `SubQueryEnv.sharedScalars`, `SubQueryEnv.descEnv`, `SubQueryEnv.dfsEnv`: sub-root query
  environment records and projections.
* `QueryCoordOneEnv`, `encQueryCoordOneEnv`, `queryCoordOneEnvOf`, `QueryEnv`, `encQueryEnv`,
  `queryEnvOf`, `QueryEnv.routeZeroEnv`, `QueryRealArgs`, `encQueryRealArgs`: level-1 and external
  query environments and argument records.
* `queryModSet`, `queryRealCost`: shared canonical modifies-set and worst-case memory cost bound.
* `queryRealGenProg`, `QueryRealPre`: top-level deterministic `O(1)` dictionary lookup program and
  named `Prop` safety domain.

## Main results

* `realizes_queryRealGen`: uniform parameter-free `Realizes .exact` (`work = 0`) certificate for
  `queryRealGenProg`.
* `queryReal_spec`: canonical `QueryRealPre` and `Memory.FramedTriple` specification
  (`CanonicalCoordPost` over `TreeMemRep`, `WellFormed`, and `queryModSet`).
* `CanonicalCoordPost.trans`, `canonical_step_fwd`, `eq_none_of_misses_ge3`,
  `nodeQuery_hit_or_miss`, `canonical_step_and_dfsProbe`, `canonical_rootQuery_probe`: shared
  postcondition composition, canonical forward coordinate step, `WellFormedPadded` probe hit/miss
  reductions, and level-`1` / level-`2 → 3` DFS probe bundles for root-to-leaf lookup and
  overwrite.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsProbe
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage

/-! ## Section 1: Query Environments, Arguments, Results, and Cost Bounds -/

/-- `2`-word dictionary query result (`found = 1` with `val` on hit, `⟨0, 0⟩` on miss). -/
structure QueryResult where
  /-- Hit indicator (`1` if present, `0` if absent). -/
  found : ℕ
  /-- Associated value on hit (`0` on miss). -/
  val : ℕ
  deriving DecidableEq

/-- Faithful `2`-word register encoding of `QueryResult`. -/
word_enc_structure encQueryResult : QueryResult where
  found : wordWords, val : wordWords

instance : WordEncoding QueryResult := ⟨2, encQueryResult⟩

/-- Encode an optional lookup value `Option ℕ` as a `2`-word `QueryResult`. -/
@[expose] def queryResultOf : Option ℕ → QueryResult
  | none => ⟨0, 0⟩
  | some v => ⟨1, v⟩

/-- `11` extra scalar fields beyond `NodeSubEnv` needed to assemble `DescLookupEnv` and `DfsEnv`
in registers. -/
structure DfsExtra where
  /-- Base word address of the Four-Russians `clmul` lookup table. -/
  clmulBase : ℕ
  /-- Base word address of the trinomial scratch buffer. -/
  scratchBase : ℕ
  /-- Chunk bit width `clmulChunkBits cap` of the `clmul` table. -/
  bTri : ℕ
  /-- Double-tabulation character count `childRouterChars epsInv`. -/
  dtChars : ℕ
  /-- Double-tabulation repetition parameter `childRouterRep epsInv alphaInv`. -/
  dtRep : ℕ
  /-- Level-3 compressed ID bit width `P.idBits 3`. -/
  idBits3 : ℕ
  /-- Base bit offset of the level-3 DFS subtree build scratch slice. -/
  dfsScratchOff : ℕ
  /-- Base bit offset of the precomputed level-3 DFS lookup table. -/
  dfsTabOff : ℕ
  /-- Tag bit width inside each DFS lookup table entry. -/
  tagBits : ℕ
  /-- Total entry bit width `tagBits + idBits3` in the DFS lookup table. -/
  dfsEntryBits : ℕ
  /-- Binomial coefficient `(2 ^ idBits depth).choose (nLow depth)`. -/
  leafChooseUn : ℕ
  deriving DecidableEq

/-- Faithful `11`-word register encoding of `DfsExtra`. -/
word_enc_structure encDfsExtra : DfsExtra where
  clmulBase : wordWords, scratchBase : wordWords, bTri : wordWords, dtChars : wordWords,
  dtRep : wordWords, idBits3 : wordWords, dfsScratchOff : wordWords, dfsTabOff : wordWords,
  tagBits : wordWords, dfsEntryBits : wordWords, leafChooseUn : wordWords

instance : WordEncoding DfsExtra := ⟨11, encDfsExtra⟩

/-- Project the `11`-word `DfsExtra` record from `tl : TreeLayout`. -/
@[expose] def dfsExtraOf (tl : TreeLayout) : DfsExtra :=
  ⟨tl.dfs.sc.clmulBase, tl.dfs.sc.scratchBase, tl.dfs.sc.bTri, tl.dfs.sc.dtChars,
    tl.dfs.sc.dtRep, tl.dfs.idBits3, tl.dfs.dfsScratchOff, tl.dfs.dfsTabOff,
    tl.dfs.tagBits, tl.dfs.dfsEntryBits, tl.dfs.leafChooseUn⟩

/-- `44`-word sub-root query environment pairing `NodeSubEnv` (`33` words) and `DfsExtra`
(`11` words). -/
structure SubQueryEnv where
  /-- Non-root node storage environment (`33` words). -/
  ns : NodeSubEnv
  /-- Extra evaluation and DFS lookup scalars (`11` words). -/
  dx : DfsExtra
  deriving DecidableEq

/-- Faithful `44`-word register encoding of `SubQueryEnv`. -/
word_enc_structure encSubQueryEnv : SubQueryEnv where
  ns : encNodeSubEnv, dx : encDfsExtra

instance : WordEncoding SubQueryEnv := ⟨44, encSubQueryEnv⟩

/-- Project the `44`-word `SubQueryEnv` from `tl : TreeLayout`. -/
@[expose] def subQueryEnvOf (tl : TreeLayout) : SubQueryEnv :=
  ⟨nodeSubEnvOf tl, dfsExtraOf tl⟩

/-- Assemble `SharedEvalScalars` from live `SubQueryEnv` fields. -/
abbrev SubQueryEnv.sharedScalars (env : SubQueryEnv) : SharedEvalScalars :=
  { w := env.ns.ls.mm.w
    streamBase := env.ns.ls.mm.streamBase
    clmulBase := env.dx.clmulBase
    scratchBase := env.dx.scratchBase
    bTri := env.dx.bTri
    dtChars := env.dx.dtChars
    dtRep := env.dx.dtRep }

/-- Assemble `DescLookupEnv` from live `SubQueryEnv` fields. -/
abbrev SubQueryEnv.descEnv (env : SubQueryEnv) : DescLookupEnv :=
  { sc := env.sharedScalars
    descBaseOff := env.ns.ip.descBaseOff
    descFieldBits := env.ns.ip.descFieldBits }

/-- Assemble `DfsEnv` from live `SubQueryEnv` fields. -/
abbrev SubQueryEnv.dfsEnv (env : SubQueryEnv) : DfsEnv :=
  { sc := env.sharedScalars
    depth := env.ns.ls.depth
    descBaseOff := env.ns.ip.descBaseOff
    descFieldBits := env.ns.ip.descFieldBits
    cumBranchBits3 := env.ns.ls.cumBranchBits3
    idBits3 := env.dx.idBits3
    sub3BaseOff := env.ns.ls.sub3BaseOff
    sub3TotalBits := env.ns.ls.sub3TotalBits
    dfsScratchOff := env.dx.dfsScratchOff
    dfsTabOff := env.dx.dfsTabOff
    tagBits := env.dx.tagBits
    dfsEntryBits := env.dx.dfsEntryBits
    leafSubBits := env.ns.ls.subBits
    leafChooseUn := env.dx.leafChooseUn
    leafU := env.ns.ls.mm.uLeaf
    leafSubTabOff := env.ns.ls.mm.subTabOff
    leafSubEntryBits := env.ns.ls.mm.subEntryBits }

private structure SubQueryArgs where
  env : SubQueryEnv
  coord : LevelCoordWord
  deriving DecidableEq

private word_enc_structure encSubQueryArgs : SubQueryArgs where
  env : encSubQueryEnv, coord : encLevelCoordWord

private instance : WordEncoding SubQueryArgs := ⟨47, encSubQueryArgs⟩

/-- `58`-word level-1 coordinate query environment pairing `RootForestEnv` (`14` words) and
`SubQueryEnv` (`44` words). -/
structure QueryCoordOneEnv where
  /-- Level-1 root storage forest environment (`14` words). -/
  fe : RootForestEnv
  /-- Sub-root query environment (`44` words). -/
  sub : SubQueryEnv
  deriving DecidableEq

/-- Faithful `58`-word register encoding of `QueryCoordOneEnv`. -/
word_enc_structure encQueryCoordOneEnv : QueryCoordOneEnv where
  fe : encRootForestEnv, sub : encSubQueryEnv

instance : WordEncoding QueryCoordOneEnv := ⟨58, encQueryCoordOneEnv⟩

/-- Project the `58`-word `QueryCoordOneEnv` from `tl : TreeLayout`. -/
@[expose] def queryCoordOneEnvOf (tl : TreeLayout) : QueryCoordOneEnv :=
  ⟨tl.fe, subQueryEnvOf tl⟩

private structure QueryCoordOneArgs where
  env : QueryCoordOneEnv
  coord : LevelCoordWord
  deriving DecidableEq

private word_enc_structure encQueryCoordOneArgs : QueryCoordOneArgs where
  env : encQueryCoordOneEnv, coord : encLevelCoordWord

private instance : WordEncoding QueryCoordOneArgs := ⟨61, encQueryCoordOneArgs⟩

/-- `60`-word environment for external deterministic dictionary lookups (`queryRealGenProg`). -/
structure QueryEnv where
  /-- External key universe `U`. -/
  univ : ℕ
  /-- Top-level branching bit width `P.branchBits 0`. -/
  branchBits0 : ℕ
  /-- Level-1 coordinate query environment (`58` words). -/
  coordOne : QueryCoordOneEnv
  deriving DecidableEq

/-- Faithful `60`-word register encoding of `QueryEnv`. -/
word_enc_structure encQueryEnv : QueryEnv where
  univ : wordWords, branchBits0 : wordWords, coordOne : encQueryCoordOneEnv

instance : WordEncoding QueryEnv := ⟨60, encQueryEnv⟩

/-- Project the `60`-word `QueryEnv` from `tl : TreeLayout`. -/
@[expose] def queryEnvOf (tl : TreeLayout) : QueryEnv :=
  ⟨tl.dl.univ, tl.dl.branchBits0, queryCoordOneEnvOf tl⟩

/-- Assemble `RouteZeroEnv` from live `QueryEnv` fields. -/
abbrev QueryEnv.routeZeroEnv (qe : QueryEnv) : RouteZeroEnv :=
  ⟨qe.univ, qe.branchBits0, qe.coordOne.sub.descEnv⟩

/-- `61`-word argument bundle `(env, key)` for `queryRealGenProg`. -/
structure QueryRealArgs where
  /-- External query environment (`60` words). -/
  env : QueryEnv
  /-- External dictionary key `u < U`. -/
  key : ℕ
  deriving DecidableEq

/-- Faithful `61`-word register encoding of `QueryRealArgs`. -/
word_enc_structure encQueryRealArgs : QueryRealArgs where
  env : encQueryEnv, key : wordWords

instance : WordEncoding QueryRealArgs := ⟨61, encQueryRealArgs⟩

/-- Word addresses modified by canonical dictionary queries: the trinomial scratch buffer at `base`
and the pre-forest bitstream slice (containing the leaf staging header slot `workTmpHdrOff`). -/
@[expose] def queryModSet {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ) : Set ℕ :=
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  Set.Ico base (base + scratchWords P w) ∪
    Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w)

private def stepAndProbeDfsCost (P : TreeSchedule) : ℕ :=
  96 + (routerRoundCostBound P 2 P.cap + idCompressorCostBound P 3 P.cap) + 64

private def querySub2Cost (P : TreeSchedule) : ℕ :=
  96 + (routerRoundCostBound P 1 P.cap + idCompressorCostBound P 2 P.cap) +
    (54 + if 3 ≤ P.depth then stepAndProbeDfsCost P else 0)

private def queryCoordOneCost (P : TreeSchedule) : ℕ :=
  270 + querySub2Cost P

/-- Worst-case memory cost bound for `queryRealGenProg`: level-`0 → 1` routing, level-`1` root
lookup (`≤ 270`), level-`1 → 2` step and level-`2` node lookup (`≤ 54`), plus the level-`2 → 3`
step, DFS probe (`≤ 10`), and candidate node lookup (`≤ 54`) when `3 ≤ P.depth`. -/
@[expose] def queryRealCost (P : TreeSchedule) : ℕ :=
  96 + (routerRoundCostBound P 0 P.cap + idCompressorCostBound P 1 P.cap) +
    (270 + (96 + (routerRoundCostBound P 1 P.cap + idCompressorCostBound P 2 P.cap) +
      (54 + if 3 ≤ P.depth then
        96 + (routerRoundCostBound P 2 P.cap + idCompressorCostBound P 3 P.cap) + 64
      else 0)))

/-! ## Section 2: Shared Private Framing and Match Helpers -/

private structure EqHitArgs where
  flag : ℕ
  quot : ℕ
  expected : ℕ
  deriving DecidableEq

private word_enc_structure encEqHitArgs : EqHitArgs where
  flag : wordWords, quot : wordWords, expected : wordWords

private instance : WordEncoding EqHitArgs := ⟨3, encEqHitArgs⟩

private def eqHitFlagGenProg (a : EqHitArgs) : Memory.Prog ℕ :=
  if a.flag = 1 then
    if a.quot = a.expected then pure 1 else pure 0
  else
    pure 0

private theorem realizes_eqHitFlagGen :
    Realizes .exact eqHitFlagGenProg WordEncoding.encode WordEncoding.encode
      (fun w _ _ => 1 ≤ w) (fun _ _ => 0) := by
  realize
  all_goals
    have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega : w ≠ 0)
    dsimp only [Fits]
    omega

private theorem eqHitFlag_framedTriple (w : ℕ) (a : EqHitArgs) (s : Memory.State) :
    Memory.FramedTriple w s (eqHitFlagGenProg a) 0 ∅ fun r t =>
      r = (if a.flag = 1 ∧ a.quot = a.expected then 1 else 0) ∧ t = s := by
  dsimp only [eqHitFlagGenProg]
  by_cases hf : a.flag = 1 <;> by_cases hq : a.quot = a.expected <;>
    simp only [hf, hq, and_self, and_false, false_and, ↓reduceIte] <;>
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

private theorem clientState_eqHitFlagGenProg (a : EqHitArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (eqHitFlagGenProg a) = s := by
  obtain ⟨_, _, _, _, hst⟩ := framedTriple_iff_realization.mp (eqHitFlag_framedTriple 1 a s)
  exact hst

private theorem clientResult_eqHitFlagGenProg (a : EqHitArgs) (s : Memory.State) :
    (Memory.spec 0).clientResult s (eqHitFlagGenProg a) =
      if a.flag = 1 ∧ a.quot = a.expected then 1 else 0 := by
  obtain ⟨_, _, _, hres, _⟩ := framedTriple_iff_realization.mp (eqHitFlag_framedTriple 1 a s)
  exact hres

private theorem eqHitFlag_branch {w c : ℕ} {a : EqHitArgs} {s : Memory.State}
    {M : Set ℕ} {Q : QueryResult → Memory.State → Prop}
    {pHit pMiss : Memory.Prog QueryResult}
    (hHit : a.flag = 1 ∧ a.quot = a.expected → Memory.FramedTriple w s pHit c M Q)
    (hMiss : ¬(a.flag = 1 ∧ a.quot = a.expected) → Memory.FramedTriple w s pMiss c M Q) :
    Memory.FramedTriple w s (do
        let hit ← eqHitFlagGenProg a
        if hit = 1 then pHit else pMiss) c M Q := by
  refine ((eqHitFlag_framedTriple w a s).call_eq (c₂ := c) (Set.empty_subset _) ?_).mono
    (Nat.zero_add c).le fun _ _ hp => hp
  by_cases hc : a.flag = 1 ∧ a.quot = a.expected
  · rw [ite_eq_left hc, ite_eq_left rfl]
    exact hHit hc
  · rw [ite_eq_right hc, ite_eq_right Nat.zero_ne_one]
    exact hMiss hc

/-- Compose two sequential `CanonicalCoordPost` certificates, keeping the second step's result and
updated abstract tree state `st'` while chaining frontier and `rootForestPot` equalities. -/
theorem CanonicalCoordPost.trans
    {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st st' : (canonicalSchedule h).TreeState} {s t s' : Memory.State}
    {α β : Type} {e₁ r₁ : α} {e₂ r₂ : β}
    (h1 : CanonicalCoordPost h w base padCard scheme st s e₁ r₁ t)
    (h2 : CanonicalCoordPost h w base padCard scheme st' t e₂ r₂ s') :
    CanonicalCoordPost h w base padCard scheme st' s e₂ r₂ s' :=
  ⟨h2.result_eq, h2.frontier_eq.trans h1.frontier_eq, h2.wf, h2.rep, h2.pot_eq.trans h1.pot_eq⟩

/-- Canonical forward coordinate step `m → m + 1` along `x`'s `levelCoordEquiv` path, returning
`StepGlobalCoordFwdPre`, the `Memory.FramedTriple` producing level-`(m + 1)` coordinates, and the
preserved post-state frontier bound. -/
theorem canonical_step_fwd
    {U V n R p_min q_min p_max q_max w base padCard m : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (h1 : 1 ≤ m) (hm : m < (canonicalSchedule h).depth)
    (x : Fin (canonicalSchedule h).paddedUniv) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let cm := st.seeds.levelCoordEquiv m h1 hm.le x
    let cnext := st.seeds.levelCoordEquiv (m + 1) (Nat.le_succ_of_le h1) hm x
    let prog := stepGlobalCoordFwdGenProg
      ⟨(subQueryEnvOf tl).descEnv, m, ⟨cm.node.val, cm.id.val, cm.quot.val⟩⟩
    let s1 := (Memory.spec 0).clientState s prog
    StepGlobalCoordFwdPre w
      ⟨(subQueryEnvOf tl).descEnv, m, ⟨cm.node.val, cm.id.val, cm.quot.val⟩⟩ s ∧
    Memory.FramedTriple w s prog
      (96 + (routerRoundCostBound P m P.cap + idCompressorCostBound P (m + 1) P.cap))
      (Set.Ico base (base + scratchWords P w))
      (CanonicalCoordPost h w base padCard scheme st s
        ⟨cnext.node.val, cnext.id.val, cnext.quot.val⟩) ∧
    base + totalSpaceWords h w ≤ s1.frontier := by
  intro P tl cm cnext prog s1
  have hc_eq : st.seeds.stepCoordEquiv h1 hm cm = cnext := by
    dsimp only [cm, cnext]
    rw [st.seeds.levelCoordEquiv_succ h1 hm, Equiv.trans_apply]
  obtain ⟨hpre, hft⟩ := stepGlobalCoordFwd_spec hU hfr hwf hrep h1 hm cm
  rw [hc_eq] at hft
  obtain ⟨_, _, _, hpost⟩ := framedTriple_iff_realization.mp hft
  exact ⟨hpre, hft, hpost.frontier_eq ▸ hfr⟩

/-- Under `WellFormedPadded`, missing levels `1` and `2` together with every `nodeDom` at levels
`3 ≤ j ≤ P.depth` forces `d x = none`. -/
theorem eq_none_of_misses_ge3 {P : TreeSchedule}
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwfp : st.WellFormedPadded scheme d storeLvl) (x : Fin P.paddedUniv)
    (hm1 : storeLvl x ≠ 1) (hm2 : storeLvl x ≠ 2)
    (hhigh : ∀ (j : ℕ) (hj3 : 3 ≤ j) (hjd : j ≤ P.depth),
      st.seeds.idAt j (Nat.le_trans (by decide : 1 ≤ 3) hj3) hjd x ∉
        st.nodeDom j (Nat.le_trans (by decide : 1 ≤ 3) hj3) hjd (st.seeds.nodeAt j hjd x)) :
    d x = none :=
  eq_none_of_misses hwfp (by decide : 1 ≤ 3) x
    (fun j h1j hj3 => by rcases show j = 1 ∨ j = 2 by omega with rfl | rfl <;> assumption) hhigh

private theorem nodeQuery_mem_result_eq {P : TreeSchedule}
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwfp : st.WellFormedPadded scheme d storeLvl) {j0 : ℕ} (h1 : 1 ≤ j0) (hjd : j0 ≤ P.depth)
    (x : Fin P.paddedUniv)
    (hmem : st.seeds.idAt j0 h1 hjd x ∈ st.nodeDom j0 h1 hjd (st.seeds.nodeAt j0 hjd x)) :
    let res := nodeQueryResultOf
      (st.nodeQuery scheme j0 h1 hjd (st.seeds.nodeAt j0 hjd x) (st.seeds.idAt j0 h1 hjd x))
    (if res.found = 1 then
      if res.quot = (st.seeds.quotAt j0 h1 hjd x).val then ⟨1, res.val⟩ else ⟨0, 0⟩
    else ⟨0, 0⟩) = queryResultOf ((d x).map Fin.val) := by
  have hm_d := nodeQuery_match_eq_of_mem_nodeDom hwfp h1 hjd x hmem
  rcases hnq : st.nodeQuery scheme j0 h1 hjd (st.seeds.nodeAt j0 hjd x)
      (st.seeds.idAt j0 h1 hjd x) with _ | ⟨q, v⟩ <;> rw [hnq] at hm_d
  · rw [← hm_d]
    rfl
  · by_cases hqq : q.val = (st.seeds.quotAt j0 h1 hjd x).val
    · simp only [nodeQueryResultOf, hqq, ↓reduceIte, beq_iff_eq.mpr (Fin.ext hqq)] at hm_d ⊢
      rw [← hm_d]
      rfl
    · have hbf : (q == st.seeds.quotAt j0 h1 hjd x) = false :=
        beq_eq_false_iff_ne.mpr fun he => hqq (congrArg Fin.val he)
      simp only [nodeQueryResultOf, hqq, hbf, Bool.false_eq_true, ↓reduceIte] at hm_d ⊢
      rw [← hm_d]
      rfl

/-- Classify a decoded `(f, qHit, vHit)` probe of `st.nodeQuery` at level `ℓ` along `x`'s routed
path under `WellFormedPadded`: a flag-and-quotient match gives `storeLvl x = ℓ` and
`(d x).map Fin.val = some vHit`, while a mismatch gives `storeLvl x ≠ ℓ`. -/
theorem nodeQuery_hit_or_miss {P : TreeSchedule}
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwfp : st.WellFormedPadded scheme d storeLvl) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (x : Fin P.paddedUniv) {f qHit vHit : ℕ}
    (hnone : st.nodeQuery scheme ℓ h1 hℓ (st.seeds.nodeAt ℓ hℓ x)
      (st.seeds.idAt ℓ h1 hℓ x) = none → f = 0)
    (hsome : ∀ q v, st.nodeQuery scheme ℓ h1 hℓ (st.seeds.nodeAt ℓ hℓ x)
      (st.seeds.idAt ℓ h1 hℓ x) = some (q, v) → f = 1 ∧ qHit = q.val ∧ vHit = v.val) :
    (f = 1 ∧ qHit = (st.seeds.quotAt ℓ h1 hℓ x).val →
      storeLvl x = ℓ ∧ (d x).map Fin.val = some vHit) ∧
    (¬(f = 1 ∧ qHit = (st.seeds.quotAt ℓ h1 hℓ x).val) → storeLvl x ≠ ℓ) := by
  have hm := TreeSchedule.TreeState.nodeQuery_match_iff hwfp h1 hℓ x
  rcases hq : st.nodeQuery scheme ℓ h1 hℓ (st.seeds.nodeAt ℓ hℓ x)
      (st.seeds.idAt ℓ h1 hℓ x) with _ | ⟨q, v⟩ <;> rw [hq] at hm
  · exact ⟨fun h => absurd (h.1.symm.trans (hnone hq)) Nat.one_ne_zero,
      fun _ => storeLvl_ne_of_nodeQuery_miss hwfp h1 hℓ x (hq ▸ rfl)⟩
  · obtain ⟨rfl, rfl, rfl⟩ := hsome q v hq
    refine ⟨fun ⟨_, hqq⟩ => ?_, fun hnot => storeLvl_ne_of_nodeQuery_miss hwfp h1 hℓ x (by
      rw [hq]
      dsimp only
      rw [beq_eq_false_iff_ne.mpr fun he => hnot ⟨rfl, congrArg Fin.val he⟩]
      rfl)⟩
    have hqb : (q == st.seeds.quotAt ℓ h1 hℓ x) = true := beq_iff_eq.mpr (Fin.ext hqq)
    dsimp only at hm
    rw [hqb, ite_eq_left rfl] at hm
    by_cases hsl : storeLvl x = ℓ
    · rw [ite_eq_left hsl] at hm
      rw [← hm]
      exact ⟨hsl, rfl⟩
    · rw [ite_eq_right hsl] at hm
      cases hm

private theorem canonical_dfsProbeReady
    {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (h3 : 3 ≤ (canonicalSchedule h).depth) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    DfsProbeReady P (canonicalLayoutOffsets P) tl.dfs w (forestBitOffOf P) P.cap s := by
  intro P tl
  have hrdy := canonical_seedEvalReady_forest h hU hfr hrep.clmulRep
  obtain ⟨_, _, _, _, hr', _, _, _, _⟩ := canonical_dfsProbePre hU hfr hrep h3
    ⟨0, P.numNodes_pos 3⟩ ⟨0, Nat.two_pow_pos _⟩ ⟨0, P.quotUniv_pos 3⟩
  obtain ⟨ho1, ho2, ho3⟩ :
      tl.dfs.descBaseOff + (P.depth + 1) * (24 * tl.dfs.descFieldBits) ≤ forestBitOffOf P ∧
      tl.dfs.sub3BaseOff + P.numNodes 3 * tl.dfs.sub3TotalBits ≤ forestBitOffOf P ∧
      tl.dfs.dfsTabOff + 2 ^ (tl.dfs.sub3TotalBits + P.idBits 3) * tl.dfs.dfsEntryBits ≤
        forestBitOffOf P := by
    have hwth := (canonical_workTmpHdr_bounds h).1
    dsimp only [P, tl, canonicalTreeLayout, mkCanonicalDfsEnv, workTmpHdrOffOf,
      leafSpillHdrBaseOffOf, leafSub2BaseOffOf, sub3BaseOffOf, metaRegionOffOf, waitRegionOffOf,
      altSeedRegionOffOf, seedRegionOffOf, dfsTabOffOf, dfsScratchOffOf, sub3RegionBitsOf,
      dfsTabBitsOf] at hwth ⊢
    simp only [h3, ↓reduceIte] at hwth ⊢
    omega
  have hq_fit : Fits w (P.quotUniv P.depth) :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide))
      ((two_mul_quotUniv_lt_univ h (by omega) le_rfl).trans_le hU)
  exact ⟨rfl, h3, rfl, rfl, rfl, rfl, rfl, hr'.tagBits_pos, hr'.tagBits_lt, hr'.dfsEntry_le_w,
    hr'.descField_le_w, hq_fit, ho1, ho1.trans_lt hrdy.hfit_tb, ho2,
    ho2.trans_lt hrdy.hfit_tb, ho3, ho3.trans_lt hrdy.hfit_tb, hrdy.hfr_st,
    hrep.descRep⟩

/-- Canonical level-`2 → 3` forward step followed by `dfsProbeGenProg` along `x`'s routed path
(`3 ≤ depth`): returns both preconditions, the post-step `CanonicalCoordPost`, a continuation rule
sequencing any `k : DfsProbeResult → Memory.Prog α` from `s1` and `rD`, and the miss/hit-level
classification expressed directly in terms of `x`. -/
theorem canonical_step_and_dfsProbe
    {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (h3 : 3 ≤ (canonicalSchedule h).depth)
    (x : Fin (canonicalSchedule h).paddedUniv) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let c2 := st.seeds.levelCoordEquiv 2 (by decide) (Nat.le_of_succ_le h3) x
    let c3 := st.seeds.levelCoordEquiv 3 (by decide) h3 x
    let sprog := stepGlobalCoordFwdGenProg
      ⟨(subQueryEnvOf tl).descEnv, 2, ⟨c2.node.val, c2.id.val, c2.quot.val⟩⟩
    let s1 := (Memory.spec 0).clientState s sprog
    let dprog := dfsProbeGenProg ⟨tl.dfs, c3.node.val, c3.id.val, c3.quot.val⟩
    let rD := (Memory.spec 0).clientResult s1 dprog
    StepGlobalCoordFwdPre w
      ⟨(subQueryEnvOf tl).descEnv, 2, ⟨c2.node.val, c2.id.val, c2.quot.val⟩⟩ s ∧
    DfsProbePre w ⟨tl.dfs, c3.node.val, c3.id.val, c3.quot.val⟩ s1 ∧
    CanonicalCoordPost h w base padCard scheme st s
      ⟨c3.node.val, c3.id.val, c3.quot.val⟩ ((Memory.spec 0).clientResult s sprog) s1 ∧
    (∀ {α : Type} {c : ℕ} {M : Set ℕ} {Q : α → Memory.State → Prop}
        (k : DfsProbeResult → Memory.Prog α),
      Set.Ico base (base + scratchWords P w) ⊆ M →
      Memory.FramedTriple w s1 (k rD) c M Q →
      Memory.FramedTriple w s
        (sprog >>= fun c3' =>
          dfsProbeGenProg ⟨(subQueryEnvOf tl).dfsEnv, c3'.node, c3'.id, c3'.quot⟩ >>= k)
        (96 + (routerRoundCostBound P 2 P.cap + idCompressorCostBound P 3 P.cap) + (10 + c)) M Q) ∧
    ((rD.level = 0 ∧
        ∀ (j : ℕ) (hj3 : 3 ≤ j) (hjd : j ≤ P.depth),
          st.seeds.idAt j (Nat.le_trans (by decide : 1 ≤ 3) hj3) hjd x ∉
            st.nodeDom j (Nat.le_trans (by decide : 1 ≤ 3) hj3) hjd (st.seeds.nodeAt j hjd x)) ∨
      (∃ (hj3 : 3 ≤ rD.level) (hjd : rD.level ≤ P.depth),
        (st.seeds.nodeAt rD.level hjd x).val = rD.node ∧
        (st.seeds.idAt rD.level (Nat.le_trans (by decide : 1 ≤ 3) hj3) hjd x).val = rD.id ∧
        (st.seeds.quotAt rD.level (Nat.le_trans (by decide : 1 ≤ 3) hj3) hjd x).val = rD.quot ∧
        st.seeds.idAt rD.level (Nat.le_trans (by decide : 1 ≤ 3) hj3) hjd x ∈
          st.nodeDom rD.level (Nat.le_trans (by decide : 1 ≤ 3) hj3) hjd
            (st.seeds.nodeAt rD.level hjd x))) := by
  intro P tl c2 c3 sprog s1 dprog rD
  obtain ⟨hsf_pre, hsf_ft, hfr1⟩ := canonical_step_fwd hU hfr hwf hrep (m := 2) (by decide) h3 x
  obtain ⟨_, _, _, hsf_post⟩ := framedTriple_iff_realization.mp hsf_ft
  have hdp_pre := canonical_dfsProbePre hU hfr1 hsf_post.rep h3 c3.node c3.id c3.quot
  have hdp_ft := dfsProbe_framedTriple (canonical_dfsProbeReady hU hfr1 hsf_post.rep h3)
    hsf_post.rep.dfsTabRep c3.node c3.id c3.quot (hsf_post.rep.sub3Matches h3 c3.node)
  have hx_c3 : (st.seeds.levelCoordEquiv 3 (Nat.le_add_left 1 2) h3).symm
      ⟨c3.node, c3.id, c3.quot⟩ = x := Equiv.symm_apply_apply _ x
  obtain ⟨_, _, _, _, hdp_cases⟩ := framedTriple_iff_realization.mp hdp_ft
  refine ⟨hsf_pre, hdp_pre, hsf_post, fun k hM hk => ?_, ?_⟩
  · refine hsf_ft.seq hM ?_
    rw [hsf_post.result_eq]
    refine hdp_ft.seq (Set.empty_subset _) ?_
    rwa [clientState_dfsProbeGenProg]
  · rcases hdp_cases with ⟨hj0, hmiss⟩ | ⟨hj3, hjd, hu, hid, hq, hmem⟩
    · exact Or.inl ⟨hj0, fun j hj3 hjd => hx_c3 ▸ hmiss j hj3 hjd⟩
    · rw [hx_c3] at hu hid hq hmem
      exact Or.inr ⟨hj3, hjd, hu, hid, hq, hmem⟩

/-- Canonical level-`1` `rootQueryGenProg` probe along `x`'s routed path from `RootStorageRep` under
`U ≤ 2 ^ w` and `V ≤ 2 ^ w`: returns `RootPointOpPre`, the read-only cost-`270`
`Memory.FramedTriple`, exact `clientState` preservation, and the `WellFormedPadded` hit/miss
classification at level `1`. -/
theorem canonical_rootQuery_probe
    {U V n R p_min q_min p_max q_max w base : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {d : (canonicalSchedule h).PaddedDict}
    {storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hroot : RootStorageRep h (canonicalTreeLayout h w base).fe
      (fun v => (st.roots v).table) s.mem)
    (hwfp : st.WellFormedPadded scheme d storeLvl)
    (x : Fin (canonicalSchedule h).paddedUniv) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let c1 := st.seeds.levelCoordEquiv 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) x
    let prog := rootQueryGenProg (tl.fe, (c1.node.val, c1.id.val))
    let r1 := (Memory.spec 0).clientResult s prog
    RootPointOpPre w (tl.fe, (c1.node.val, c1.id.val)) s ∧
    Memory.FramedTriple w s prog 270 ∅ (fun _ t => t = s) ∧
    (Memory.spec 0).clientState s prog = s ∧
    (r1.hitFlag = 1 ∧ r1.quot = c1.quot.val →
      storeLvl x = 1 ∧ (d x).map Fin.val = some r1.val) ∧
    (¬(r1.hitFlag = 1 ∧ r1.quot = c1.quot.val) → storeLvl x ≠ 1) := by
  intro P tl c1 prog r1
  have h1_le : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hv_rf := canonical_rootForestEnvValid h hU hV hfr
  have hrq_ft := rootQueryGenProg_framedTriple hv_rf hroot c1.node c1.id
  obtain ⟨vals, hcore, _⟩ := hroot
  have hrq_pre : RootPointOpPre w (tl.fe, (c1.node.val, c1.id.val)) s :=
    ⟨U, V, n, R, p_min, q_min, p_max, q_max, layoutTotalBits h, vals, h, hv_rf, hcore,
      hcore.fe_eq ▸ c1.node.isLt, hcore.fe_eq ▸ c1.id.isLt⟩
  obtain ⟨_, _, _, hrq_st, hrq_res⟩ := framedTriple_iff_realization.mp hrq_ft
  have hr1 : r1 = match st.nodeQuery scheme 1 le_rfl h1_le
      (st.seeds.nodeAt 1 h1_le x) (st.seeds.idAt 1 le_rfl h1_le x) with
    | none => ⟨0, 0, 0⟩ | some (q, v) => ⟨1, q.val, v.val⟩ := by
    rw [← st.seeds.levelCoordEquiv_node le_rfl h1_le x, st.nodeQuery_one scheme le_rfl h1_le]
    exact hrq_res
  obtain ⟨hhit_d, hmiss_lvl⟩ := nodeQuery_hit_or_miss hwfp le_rfl h1_le x
    (fun hq => congrArg RootQueryResult.hitFlag (hq ▸ hr1))
    (fun _ _ hq => ⟨congrArg RootQueryResult.hitFlag (hq ▸ hr1),
      congrArg RootQueryResult.quot (hq ▸ hr1), congrArg RootQueryResult.val (hq ▸ hr1)⟩)
  exact ⟨hrq_pre, hrq_ft.mono le_rfl fun _ _ hp => hp.1, hrq_st, hhit_d, hmiss_lvl⟩

/-! ## Section 3: Level-3 DFS Step and Candidate Verification (`stepAndProbeDfsGenProg`) -/

private def stepAndProbeDfsGenProg (a : SubQueryArgs) : Memory.Prog QueryResult := do
  let c3 ← stepGlobalCoordFwdGenProg ⟨a.env.descEnv, 2, a.coord⟩
  let r ← dfsProbeGenProg ⟨a.env.dfsEnv, c3.node, c3.id, c3.quot⟩
  if r.level = 0 then
    pure ⟨0, 0⟩
  else
    let res ← nodeQuerySubGenProg ⟨a.env.ns, r.level, r.node, r.id⟩
    if res.found = 1 then
      if res.quot = r.quot then pure ⟨1, res.val⟩ else pure ⟨0, 0⟩
    else
      pure ⟨0, 0⟩

private structure StepAndProbeDfsPre (w : ℕ) (a : SubQueryArgs) (s : Memory.State) : Prop where
  step_pre : StepGlobalCoordFwdPre w ⟨a.env.descEnv, 2, a.coord⟩ s
  probe_pre :
    let prog := stepGlobalCoordFwdGenProg ⟨a.env.descEnv, 2, a.coord⟩
    let c3 := (Memory.spec 0).clientResult s prog
    let s1 := (Memory.spec 0).clientState s prog
    DfsProbePre w ⟨a.env.dfsEnv, c3.node, c3.id, c3.quot⟩ s1
  hit_pre :
    let prog := stepGlobalCoordFwdGenProg ⟨a.env.descEnv, 2, a.coord⟩
    let c3 := (Memory.spec 0).clientResult s prog
    let s1 := (Memory.spec 0).clientState s prog
    let r := (Memory.spec 0).clientResult s1
      (dfsProbeGenProg ⟨a.env.dfsEnv, c3.node, c3.id, c3.quot⟩)
    r.level ≠ 0 → NodeQuerySubPre w ⟨a.env.ns, r.level, r.node, r.id⟩ s1

private theorem realizes_stepAndProbeDfsGen :
    Realizes .exact stepAndProbeDfsGenProg WordEncoding.encode WordEncoding.encode
      StepAndProbeDfsPre (fun _ _ => 0) := by
  realize [realizes_stepGlobalCoordFwdGen, realizes_dfsProbeGen, realizes_nodeQuerySubGen]
  all_goals
    obtain ⟨⟨_, _, hw1, _⟩, _⟩ := h.step_pre
    have h2w : 2 < 2 ^ w :=
      Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos hw1)
    try rw [clientState_dfsProbeGenProg]
    first
    | exact h.step_pre
    | exact h.probe_pre
    | exact h.hit_pre ‹_›
    | exact h2w
    | exact Nat.lt_of_succ_lt h2w

private theorem stepAndProbeDfs_spec
    {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {d : (canonicalSchedule h).PaddedDict}
    {storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V < 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (hwfp : st.WellFormedPadded scheme d storeLvl)
    (h3 : 3 ≤ (canonicalSchedule h).depth)
    (x : Fin (canonicalSchedule h).paddedUniv)
    (hm1 : storeLvl x ≠ 1) (hm2 : storeLvl x ≠ 2) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let c2 := st.seeds.levelCoordEquiv 2 (by decide) (Nat.le_of_succ_le h3) x
    let arg : SubQueryArgs := ⟨subQueryEnvOf tl, ⟨c2.node.val, c2.id.val, c2.quot.val⟩⟩
    StepAndProbeDfsPre w arg s ∧
    Memory.FramedTriple w s (stepAndProbeDfsGenProg arg) (stepAndProbeDfsCost P)
      (queryModSet h w base)
      (CanonicalCoordPost h w base padCard scheme st s (queryResultOf ((d x).map Fin.val))) := by
  intro P tl c2 arg
  obtain ⟨hsf_pre, hdp_pre, hsf_post, hrun, hdp_cases⟩ :=
    canonical_step_and_dfsProbe hU hfr hwf hrep h3 x
  set c3 := st.seeds.levelCoordEquiv 3 (by decide) h3 x
  set s1 := (Memory.spec 0).clientState s (stepGlobalCoordFwdGenProg
    ⟨(subQueryEnvOf tl).descEnv, 2, ⟨c2.node.val, c2.id.val, c2.quot.val⟩⟩)
  set rD := (Memory.spec 0).clientResult s1
    (dfsProbeGenProg ⟨tl.dfs, c3.node.val, c3.id.val, c3.quot.val⟩)
  have hpre (hh : rD.level ≠ 0 → NodeQuerySubPre w ⟨arg.env.ns, rD.level, rD.node, rD.id⟩ s1) :
      StepAndProbeDfsPre w arg s := by
    refine ⟨hsf_pre, ?_, ?_⟩ <;> dsimp only [arg] <;> rw [hsf_post.result_eq] <;> assumption
  rcases hdp_cases with ⟨hj0, hmiss⟩ | ⟨hj3, hjd, hu_eq, hid_eq, hq_eq, hmem⟩
  · have hd_none := eq_none_of_misses_ge3 hwfp x hm1 hm2 hmiss
    refine ⟨hpre fun hne => absurd hj0 hne, ?_⟩
    dsimp only [stepAndProbeDfsGenProg, arg, stepAndProbeDfsCost]
    refine hrun (c := 54) _ Set.subset_union_left ?_
    rw [ite_eq_left hj0]
    exact (Memory.FramedTriple.pure ⟨hd_none ▸ rfl, hsf_post.frontier_eq, hsf_post.wf,
      hsf_post.rep, hsf_post.pot_eq⟩).mono (Nat.zero_le 54) fun _ _ hp => hp
  · have h1_j0 : 1 ≤ rD.level := Nat.le_trans (by decide) hj3
    obtain ⟨hnq_pre, hnq_ft⟩ := nodeQuerySub_spec hU hV (hsf_post.frontier_eq ▸ hfr) hsf_post.wf
      hsf_post.rep (Nat.le_of_succ_le hj3) hjd (st.seeds.nodeAt rD.level hjd x)
      (st.seeds.idAt _ h1_j0 hjd x)
    refine ⟨hpre fun _ => hu_eq ▸ hid_eq ▸ hnq_pre, ?_⟩
    dsimp only [stepAndProbeDfsGenProg, arg, stepAndProbeDfsCost]
    refine hrun (c := 54) _ Set.subset_union_left ?_
    rw [ite_eq_right (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hj3)), ← hu_eq, ← hid_eq]
    refine hnq_ft.call (c₂ := 0) Set.subset_union_right fun res t hres _ => ?_
    rw [← apply_ite pure, ← apply_ite pure, hres.result_eq, ← hq_eq]
    exact Memory.FramedTriple.pure (hsf_post.trans ⟨nodeQuery_mem_result_eq hwfp h1_j0 hjd x hmem,
      hres.frontier_eq, hres.wf, hres.rep, hres.pot_eq⟩)

/-! ## Section 4: Sub-Root Lookup (`querySub2GenProg`) -/

private def querySub2GenProg (a : SubQueryArgs) : Memory.Prog QueryResult := do
  let c2 ← stepGlobalCoordFwdGenProg ⟨a.env.descEnv, 1, a.coord⟩
  let r2 ← nodeQuerySubGenProg ⟨a.env.ns, 2, c2.node, c2.id⟩
  let hit2 ← eqHitFlagGenProg ⟨r2.found, r2.quot, c2.quot⟩
  if hit2 = 1 then
    pure ⟨1, r2.val⟩
  else if 3 ≤ a.env.ns.ls.depth then
    stepAndProbeDfsGenProg ⟨a.env, c2⟩
  else
    pure ⟨0, 0⟩

private structure QuerySub2Pre (w : ℕ) (a : SubQueryArgs) (s : Memory.State) : Prop where
  step_pre : StepGlobalCoordFwdPre w ⟨a.env.descEnv, 1, a.coord⟩ s
  level2_pre :
    let prog := stepGlobalCoordFwdGenProg ⟨a.env.descEnv, 1, a.coord⟩
    let c2 := (Memory.spec 0).clientResult s prog
    let s1 := (Memory.spec 0).clientState s prog
    NodeQuerySubPre w ⟨a.env.ns, 2, c2.node, c2.id⟩ s1
  dfs_pre :
    let prog := stepGlobalCoordFwdGenProg ⟨a.env.descEnv, 1, a.coord⟩
    let c2 := (Memory.spec 0).clientResult s prog
    let s1 := (Memory.spec 0).clientState s prog
    let qprog := nodeQuerySubGenProg ⟨a.env.ns, 2, c2.node, c2.id⟩
    let r2 := (Memory.spec 0).clientResult s1 qprog
    let s2 := (Memory.spec 0).clientState s1 qprog
    ¬(r2.found = 1 ∧ r2.quot = c2.quot) → 3 ≤ a.env.ns.ls.depth →
      StepAndProbeDfsPre w ⟨a.env, c2⟩ s2

private theorem realizes_querySub2Gen :
    Realizes .exact querySub2GenProg WordEncoding.encode WordEncoding.encode
      QuerySub2Pre (fun _ _ => 0) := by
  realize [realizes_stepGlobalCoordFwdGen, realizes_nodeQuerySubGen, realizes_eqHitFlagGen,
    realizes_stepAndProbeDfsGen]
  all_goals
    obtain ⟨⟨_, _, hw1, _⟩, _⟩ := h.step_pre
    have h3w : 3 < 2 ^ w :=
      Nat.lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos hw1)
    first
    | exact h.step_pre
    | exact h.level2_pre
    | exact Nat.le_of_lt hw1
    | exact h3w
    | exact Nat.lt_of_succ_lt h3w
    | exact Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h3w)
    | · rw [clientState_eqHitFlagGenProg]
        rw [clientResult_eqHitFlagGenProg] at *
        exact h.dfs_pre (fun hh => absurd (ite_eq_left hh) ‹_›) (Nat.le_of_not_lt ‹_›)

private theorem querySub2_spec
    {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {d : (canonicalSchedule h).PaddedDict}
    {storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V < 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (hwfp : st.WellFormedPadded scheme d storeLvl)
    (x : Fin (canonicalSchedule h).paddedUniv)
    (hm1 : storeLvl x ≠ 1) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let c1 := st.seeds.levelCoordEquiv 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) x
    let arg : SubQueryArgs := ⟨subQueryEnvOf tl, ⟨c1.node.val, c1.id.val, c1.quot.val⟩⟩
    QuerySub2Pre w arg s ∧
    Memory.FramedTriple w s (querySub2GenProg arg) (querySub2Cost P)
      (queryModSet h w base)
      (CanonicalCoordPost h w base padCard scheme st s (queryResultOf ((d x).map Fin.val))) := by
  intro P tl c1 arg
  have h2_le : 2 ≤ P.depth := P.two_le_depth
  obtain ⟨hsf_pre, hsf_ft, hfr1⟩ := canonical_step_fwd hU hfr hwf hrep (m := 1) le_rfl h2_le x
  obtain ⟨_, _, _, hsf_post⟩ := framedTriple_iff_realization.mp hsf_ft
  set c2 := st.seeds.levelCoordEquiv 2 (by decide) h2_le x
  set s1 := (Memory.spec 0).clientState s (stepGlobalCoordFwdGenProg
    ⟨(subQueryEnvOf tl).descEnv, 1, ⟨c1.node.val, c1.id.val, c1.quot.val⟩⟩)
  obtain ⟨hnq_pre, hnq_ft⟩ := nodeQuerySub_spec hU hV hfr1 hsf_post.wf hsf_post.rep le_rfl h2_le
    c2.node c2.id
  set prog2 := nodeQuerySubGenProg ⟨nodeSubEnvOf tl, 2, c2.node.val, c2.id.val⟩
  set s2 := (Memory.spec 0).clientState s1 prog2
  set r2 := (Memory.spec 0).clientResult s1 prog2
  obtain ⟨_, _, _, hnq_post⟩ := framedTriple_iff_realization.mp hnq_ft
  have hpost2 := hsf_post.trans hnq_post
  have hr2 : r2 = nodeQueryResultOf (st.nodeQuery scheme 2 (by decide) h2_le
      (st.seeds.nodeAt 2 h2_le x) (st.seeds.idAt 2 (by decide) h2_le x)) := by
    rw [← st.seeds.levelCoordEquiv_node (by decide) h2_le x]
    exact hnq_post.result_eq
  obtain ⟨hhit_d, hmiss_lvl⟩ := nodeQuery_hit_or_miss hwfp (by decide) h2_le x
    (fun hq => congrArg MinimapQueryResult.found (hq ▸ hr2))
    (fun _ _ hq => ⟨congrArg MinimapQueryResult.found (hq ▸ hr2),
      congrArg MinimapQueryResult.quot (hq ▸ hr2), congrArg MinimapQueryResult.val (hq ▸ hr2)⟩)
  refine ⟨?_, ?_⟩
  · refine ⟨hsf_pre, ?_, ?_⟩ <;> dsimp only [arg] <;> rw [hsf_post.result_eq]
    · exact hnq_pre
    · intro hnot h3
      exact (stepAndProbeDfs_spec hU hV (hnq_post.frontier_eq ▸ hfr1) hnq_post.wf
        hnq_post.rep hwfp h3 x hm1 (hmiss_lvl hnot)).1
  · dsimp only [querySub2GenProg, arg, querySub2Cost]
    refine hsf_ft.seq Set.subset_union_left ?_
    rw [hsf_post.result_eq]
    refine hnq_ft.seq Set.subset_union_right
      (eqHitFlag_branch (fun hhit2 => ?_) fun hnot => ?_)
    · exact (Memory.FramedTriple.pure ⟨(congrArg queryResultOf (hhit_d hhit2).2).symm,
        hpost2.frontier_eq, hpost2.wf, hpost2.rep, hpost2.pot_eq⟩).mono
        (Nat.zero_le _) fun _ _ hp => hp
    · by_cases h3 : 3 ≤ P.depth
      · rw [ite_eq_left (show 3 ≤ (subQueryEnvOf tl).ns.ls.depth from h3), ite_eq_left h3]
        exact (stepAndProbeDfs_spec hU hV (hnq_post.frontier_eq ▸ hfr1) hnq_post.wf
          hnq_post.rep hwfp h3 x hm1 (hmiss_lvl hnot)).2.mono le_rfl
          fun _ _ hp => hpost2.trans hp
      · have hd0 := eq_none_of_misses_ge3 hwfp x hm1 (hmiss_lvl hnot)
          fun _ h1 h2 => absurd (h1.trans h2) h3
        rw [ite_eq_right (show ¬3 ≤ (subQueryEnvOf tl).ns.ls.depth from h3), ite_eq_right h3]
        exact .pure ⟨hd0 ▸ rfl, hpost2.frontier_eq, hpost2.wf, hpost2.rep, hpost2.pot_eq⟩

/-! ## Section 5: Level-1 Coordinate Lookup (`queryCoordOneGenProg`) -/

private def queryCoordOneGenProg (a : QueryCoordOneArgs) : Memory.Prog QueryResult := do
  let r1 ← rootQueryGenProg (a.env.fe, (a.coord.node, a.coord.id))
  let hit1 ← eqHitFlagGenProg ⟨r1.hitFlag, r1.quot, a.coord.quot⟩
  if hit1 = 1 then
    pure ⟨1, r1.val⟩
  else
    querySub2GenProg ⟨a.env.sub, a.coord⟩

private structure QueryCoordOnePre (w : ℕ) (a : QueryCoordOneArgs) (s : Memory.State) : Prop where
  root_pre : RootPointOpPre w (a.env.fe, (a.coord.node, a.coord.id)) s
  miss_pre :
    let prog := rootQueryGenProg (a.env.fe, (a.coord.node, a.coord.id))
    let r1 := (Memory.spec 0).clientResult s prog
    let s1 := (Memory.spec 0).clientState s prog
    ¬(r1.hitFlag = 1 ∧ r1.quot = a.coord.quot) → QuerySub2Pre w ⟨a.env.sub, a.coord⟩ s1

private theorem realizes_queryCoordOneGen :
    Realizes .exact queryCoordOneGenProg WordEncoding.encode WordEncoding.encode
      QueryCoordOnePre (fun _ _ => 0) := by
  realize [realizes_rootQueryGen, realizes_eqHitFlagGen, realizes_querySub2Gen]
  all_goals
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hv, _, _, _⟩ := h.root_pre
    have hw96 : 96 ≤ w := hv.w_ge
    have h1w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega : w ≠ 0)
    first
    | exact h.root_pre
    | exact Nat.le_trans (by decide) hw96
    | exact h1w
    | · rw [clientState_eqHitFlagGenProg]
        rw [clientResult_eqHitFlagGenProg] at *
        exact h.miss_pre fun hh => absurd (ite_eq_left hh) ‹_›

private theorem queryCoordOne_spec
    {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {d : (canonicalSchedule h).PaddedDict}
    {storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V < 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (hwfp : st.WellFormedPadded scheme d storeLvl)
    (x : Fin (canonicalSchedule h).paddedUniv) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let c1 := st.seeds.levelCoordEquiv 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) x
    let arg : QueryCoordOneArgs := ⟨queryCoordOneEnvOf tl, ⟨c1.node.val, c1.id.val, c1.quot.val⟩⟩
    QueryCoordOnePre w arg s ∧
    Memory.FramedTriple w s (queryCoordOneGenProg arg) (queryCoordOneCost P)
      (queryModSet h w base)
      (CanonicalCoordPost h w base padCard scheme st s (queryResultOf ((d x).map Fin.val))) := by
  intro P tl c1 arg
  obtain ⟨hrq_pre, hrq_ft, hrq_st, hhit_d, hmiss_lvl⟩ :=
    canonical_rootQuery_probe hU hV.le hfr hrep.rootRep hwfp x
  refine ⟨⟨hrq_pre, fun hnot => hrq_st.symm ▸
      (querySub2_spec hU hV hfr hwf hrep hwfp x (hmiss_lvl hnot)).1⟩, ?_⟩
  dsimp only [queryCoordOneGenProg, arg, queryCoordOneCost]
  refine hrq_ft.seq (Set.empty_subset _) ?_
  rw [hrq_st]
  refine eqHitFlag_branch (fun hhit1 => ?_) fun hnot => ?_
  · exact (Memory.FramedTriple.pure ⟨(congrArg queryResultOf (hhit_d hhit1).2).symm,
      rfl, hwf, hrep, rfl⟩).mono (Nat.zero_le _) fun _ _ hp => hp
  · exact (querySub2_spec hU hV hfr hwf hrep hwfp x (hmiss_lvl hnot)).2

/-! ## Section 6: External Worst-Case `O(1)` Dictionary Query (`queryRealGenProg`) -/

/-- External deterministic worst-case `O(1)` dictionary lookup `⟨env, key⟩ ↦ ⟨found, val⟩`
(`0` `rand` calls). -/
def queryRealGenProg (a : QueryRealArgs) : Memory.Prog QueryResult := do
  let c1 ← routeKeyToCoordOneGenProg (a.env.routeZeroEnv, (0, a.key))
  queryCoordOneGenProg ⟨a.env.coordOne, c1⟩

private structure QueryRealPreBody (w : ℕ) (a : QueryRealArgs) (s : Memory.State) : Prop where
  route_pre : RouteKeyToCoordOnePre w (a.env.routeZeroEnv, (0, a.key)) s
  coord_pre :
    let prog := routeKeyToCoordOneGenProg (a.env.routeZeroEnv, (0, a.key))
    let c1 := (Memory.spec 0).clientResult s prog
    let s1 := (Memory.spec 0).clientState s prog
    QueryCoordOnePre w ⟨a.env.coordOne, c1⟩ s1

/-- Safety domain for `queryRealGenProg`: top-level `0 → 1` routing and post-routing level-1
coordinate lookup preconditions. -/
def QueryRealPre (w : ℕ) (a : QueryRealArgs) (s : Memory.State) : Prop :=
  QueryRealPreBody w a s

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for `queryRealGenProg`. -/
theorem realizes_queryRealGen :
    Realizes .exact queryRealGenProg WordEncoding.encode WordEncoding.encode
      QueryRealPre (fun _ _ => 0) := by
  realize [realizes_routeKeyToCoordOneGen, realizes_queryCoordOneGen]
  all_goals
    obtain ⟨hr, hc⟩ := h
    first | exact hr | exact hc

/-- Canonical `QueryRealPre` and `Memory.FramedTriple` specification for `queryRealGenProg`:
returns `queryResultOf (dict u)` in `cost ≤ queryRealCost P`, modifying only `queryModSet h w base`
and preserving `TreeMemRep` and `rootForestPot`. -/
theorem queryReal_spec
    {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState}
    {dict : Dictionary.State (canonicalSchedule h).univ} {s : Memory.State}
    (hfitU : Fits w U) (hV : V < 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (hwfd : st.WellFormed scheme dict)
    (u : Fin (canonicalSchedule h).univ) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : QueryRealArgs := ⟨queryEnvOf tl, u.val⟩
    QueryRealPre w arg s ∧
    Memory.FramedTriple w s (queryRealGenProg arg) (queryRealCost P)
      (queryModSet h w base)
      (CanonicalCoordPost h w base padCard scheme st s (queryResultOf (dict u))) := by
  intro P tl arg
  obtain ⟨d, storeLvl, hm, hwfp⟩ := hwfd
  let x := P.embedReal u
  have hu_lt : u.val < U := lt_of_lt_of_eq u.isLt (canonicalSchedule_univ h)
  obtain ⟨hrk_pre, hrk_ft⟩ :=
    routeKeyToCoordOne_spec hfitU hfr hwf hrep x (Or.inl ⟨rfl, hu_lt, rfl⟩)
  obtain ⟨_, _, _, hrk_res, hrk_fr, hrk_wf, hrep1, hrk_pot⟩ :=
    framedTriple_iff_realization.mp hrk_ft
  obtain ⟨hqc_pre, hqc_ft⟩ :=
    queryCoordOne_spec hfitU.le hV (hrk_fr ▸ hfr) hrk_wf hrep1 hwfp x
  have hrk_res' : (Memory.spec 0).clientResult s
      (routeKeyToCoordOneGenProg (arg.env.routeZeroEnv, (0, arg.key))) =
      ⟨(st.seeds.levelCoordEquiv 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) x).node.val,
        (st.seeds.levelCoordEquiv 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) x).id.val,
        (st.seeds.levelCoordEquiv 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) x).quot.val⟩ :=
    hrk_res
  refine ⟨⟨hrk_pre, ?_⟩, ?_⟩
  · dsimp only
    rw [hrk_res']
    exact hqc_pre
  · dsimp only [queryRealGenProg, arg, queryRealCost]
    refine hrk_ft.seq Set.subset_union_left ?_
    rw [hrk_res]
    exact hqc_ft.mono le_rfl fun _ _ hp =>
      ⟨hp.result_eq.trans (congrArg queryResultOf (hm.real_eq u)), hp.frontier_eq.trans hrk_fr,
        hp.wf, hp.rep, hp.pot_eq.trans hrk_pot⟩

/-! ## Section 7: Closed Non-Vacuity Witnesses -/

/-- Unconditional concrete execution and encoding witness exercising `eqHitFlagGenProg` on hit,
quotient-mismatch miss, and not-found miss, together with `queryResultOf` and `WordEncoding`
widths. -/
private example :
    let s₀ : Memory.State := ⟨fun _ => 0, 16⟩
    Memory.FramedTriple 16 s₀ (eqHitFlagGenProg ⟨1, 5, 5⟩) 0 ∅ (fun r t => r = 1 ∧ t = s₀) ∧
    Memory.FramedTriple 16 s₀ (eqHitFlagGenProg ⟨1, 5, 6⟩) 0 ∅ (fun r t => r = 0 ∧ t = s₀) ∧
    Memory.FramedTriple 16 s₀ (eqHitFlagGenProg ⟨0, 5, 5⟩) 0 ∅ (fun r t => r = 0 ∧ t = s₀) ∧
    queryResultOf none = ⟨0, 0⟩ ∧ queryResultOf (some 7) = ⟨1, 7⟩ ∧
    WordEncoding.width SubQueryArgs = 47 ∧ WordEncoding.width QueryCoordOneArgs = 61 ∧
    WordEncoding.width QueryRealArgs = 61 :=
  ⟨(eqHitFlag_framedTriple 16 ⟨1, 5, 5⟩ _).mono le_rfl fun _ _ h => h,
    (eqHitFlag_framedTriple 16 ⟨1, 5, 6⟩ _).mono le_rfl fun _ _ h => h,
    (eqHitFlag_framedTriple 16 ⟨0, 5, 5⟩ _).mono le_rfl fun _ _ h => h,
    rfl, rfl, rfl, rfl, rfl⟩

/-- Canonical `ValidRegime` instantiation witness certifying concrete `Fits w U`, `V < 2 ^ w`, and
`3 ≤ (canonicalSchedule h).depth`, and instantiating all four canonical specs
(`stepAndProbeDfs_spec`, `querySub2_spec`, `queryCoordOne_spec`, `queryReal_spec`) conditionally
on `TreeMemRep`, `WellFormedPadded`, and `WellFormed`. -/
private example :
    ∃ (U V n R w base : ℕ) (h : ValidRegime U V n R 1 1 1 1)
      (h3 : 3 ≤ (canonicalSchedule h).depth),
      Fits w U ∧ V < 2 ^ w ∧
      ∀ scheme st dict d storeLvl padCard s,
        base + totalSpaceWords h w ≤ s.frontier → Memory.WellFormed w s →
        TreeMemRep h w base scheme st padCard s.mem → st.WellFormed scheme dict →
        st.WellFormedPadded scheme d storeLvl →
        let P := canonicalSchedule h
        let tl := canonicalTreeLayout h w base
        ∀ (u : Fin P.univ) (x : Fin P.paddedUniv),
          let c1 := st.seeds.levelCoordEquiv 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) x
          let aQ1 : QueryCoordOneArgs :=
            ⟨queryCoordOneEnvOf tl, ⟨c1.node.val, c1.id.val, c1.quot.val⟩⟩
          let aR : QueryRealArgs := ⟨queryEnvOf tl, u.val⟩
          (storeLvl x ≠ 1 → storeLvl x ≠ 2 →
            let c2 := st.seeds.levelCoordEquiv 2 (by decide) (Nat.le_of_succ_le h3) x
            let a : SubQueryArgs := ⟨subQueryEnvOf tl, ⟨c2.node.val, c2.id.val, c2.quot.val⟩⟩
            StepAndProbeDfsPre w a s ∧
            Memory.FramedTriple w s (stepAndProbeDfsGenProg a) (stepAndProbeDfsCost P)
              (queryModSet h w base)
              (CanonicalCoordPost h w base padCard scheme st s
                (queryResultOf ((d x).map Fin.val)))) ∧
          (storeLvl x ≠ 1 →
            let a : SubQueryArgs := ⟨subQueryEnvOf tl, ⟨c1.node.val, c1.id.val, c1.quot.val⟩⟩
            QuerySub2Pre w a s ∧
            Memory.FramedTriple w s (querySub2GenProg a) (querySub2Cost P)
              (queryModSet h w base)
              (CanonicalCoordPost h w base padCard scheme st s
                (queryResultOf ((d x).map Fin.val)))) ∧
          (QueryCoordOnePre w aQ1 s ∧
            Memory.FramedTriple w s (queryCoordOneGenProg aQ1) (queryCoordOneCost P)
              (queryModSet h w base)
              (CanonicalCoordPost h w base padCard scheme st s
                (queryResultOf ((d x).map Fin.val)))) ∧
          (QueryRealPre w aR s ∧
            Memory.FramedTriple w s (queryRealGenProg aR) (queryRealCost P)
              (queryModSet h w base)
              (CanonicalCoordPost h w base padCard scheme st s (queryResultOf (dict u)))) := by
  let K := thresholdN 1 1
  let L := 2 ^ (2 ^ K)
  have hK32 : 32 ≤ K := (by decide : 32 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right Nat.two_pos
    ((by decide : 5 ≤ 2560000 * (max 1 1 + 1 + 4) ^ 4).trans (poly_le_thresholdLogN 1 1)))
  have hlogK : thresholdLogN 1 1 ≤ K := (Nat.lt_two_pow_self (n := thresholdLogN 1 1)).le
  have mkReg (m : ℕ) (hm : thresholdLogN 1 1 ≤ m) :
      ValidRegime (2 ^ (2 * m)) 2 (2 ^ m) (2 ^ m) 1 1 1 1 :=
    ⟨le_rfl, le_rfl, le_rfl, by decide, Nat.pow_le_pow_right Nat.two_pos hm,
      by rw [pow_one, ← Nat.pow_mul, Nat.mul_comm m],
      by rw [pow_one, ← Nat.pow_mul, Nat.mul_comm m], Nat.two_pow_pos m, le_rfl, by
        rw [Nat.log_pow Nat.one_lt_two m]
        exact Nat.le_mul_of_pos_right _
          (Nat.lt_of_lt_of_le (by decide) ((ValidRegime.four_le_thresholdLogN 1 1).trans hm))⟩
  have hreg := mkReg L (hlogK.trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))
  have h2ls : 2 ^ Nat.logStar (2 ^ L) ≤ 128 * (K + 1) := by
    have hls (m : ℕ) (hm : 1 ≤ m) : Nat.logStar (2 ^ m) = Nat.logStar m + 1 :=
      (Nat.logStar_of_two_le (Nat.pow_le_pow_right Nat.two_pos hm)).trans
        (congrArg (· + 1) (congrArg Nat.logStar (Nat.clog_pow _ _ Nat.one_lt_two)))
    have hb := (mkReg K hlogK).two_pow_logStar_le_log_log
    rw [Nat.log_pow Nat.one_lt_two] at hb
    have hlk := Nat.log_le_self 2 K
    rw [hls L Nat.one_le_two_pow, show Nat.logStar L = _ from hls _ Nat.one_le_two_pow,
      Nat.pow_add, Nat.pow_add]
    omega
  let M := max minRedundancyRatio (2 ^ Nat.logStar (2 ^ L))
  have hM_pos : 0 < M := (Nat.two_pow_pos _).trans_le (le_max_right _ _)
  have hM_le : M ≤ 128 * (K + 1) := max_le
    ((by decide : minRedundancyRatio ≤ 128 * 33).trans (Nat.mul_le_mul_left 128 (by omega))) h2ls
  have hK_pow : 1024 * (K + 1) ≤ 2 ^ K := by
    have hm := Nat.mul_le_mul_left (2 ^ 11) (Nat.lt_two_pow_self (n := K - 11)).le
    rw [← Nat.pow_add, Nat.add_sub_of_le (by omega), show 2 ^ 11 = 2048 from by decide] at hm
    omega
  have hq1 : 1 ≤ 2 ^ L / M := Nat.div_pos ((by omega : M ≤ 1024 * (K + 1)).trans
    (hK_pow.trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))) hM_pos
  have hr_le : redundancyRatio (2 ^ L) (2 ^ L) ≤ 2 * M := by
    dsimp only [redundancyRatio, effRedundancy]
    rw [max_eq_right hq1, min_eq_right (Nat.div_le_self _ _), max_eq_left hq1]
    refine Nat.div_le_of_le_mul ((Nat.lt_mul_div_succ _ hM_pos).le.trans ?_)
    have h1 := Nat.le_mul_of_pos_right M hq1
    rw [Nat.mul_succ, Nat.two_mul, Nat.mul_add, Nat.mul_comm (2 ^ L / M)]
    omega
  have h3 : 3 ≤ (canonicalSchedule hreg).depth := by
    rw [canonicalSchedule_depth hreg]
    have h2d := two_le_treeDepth (2 ^ (2 * L)) (redundancyRatio (2 ^ L) (2 ^ L))
    by_contra hlt
    have hle := iterLog_treeDepth_le (U := 2 ^ (2 * L)) hreg.one_le_redundancyRatio
    rw [show treeDepth _ _ = 2 by omega, Nat.iterLog_succ, Nat.iterLog_succ, Nat.iterLog_zero,
      Nat.log_pow Nat.one_lt_two, Nat.mul_comm 2 L] at hle
    dsimp only [L] at hle hr_le
    rw [Nat.log_mul_base Nat.one_lt_two (Nat.two_pow_pos _).ne', Nat.log_pow Nat.one_lt_two] at hle
    omega
  have hfitU : Fits (2 * L + 1) _ := Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _)
  have hV : 2 < 2 ^ (2 * L + 1) := (pow_one 2).symm ▸ Nat.pow_lt_pow_right Nat.one_lt_two
    (Nat.lt_add_of_pos_left (Nat.mul_pos Nat.two_pos (Nat.two_pow_pos _)))
  exact ⟨2 ^ (2 * L), 2, 2 ^ L, 2 ^ L, 2 * L + 1, 0, hreg, h3, hfitU, hV,
    fun _ _ _ _ _ _ _ hfr hwf hrep hwfd hwfp u x =>
      ⟨stepAndProbeDfs_spec hfitU.le hV hfr hwf hrep hwfp h3 x,
        querySub2_spec hfitU.le hV hfr hwf hrep hwfp x,
        queryCoordOne_spec hfitU.le hV hfr hwf hrep hwfp x,
        queryReal_spec hfitU hV hfr hwf hrep hwfd u⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops

end
