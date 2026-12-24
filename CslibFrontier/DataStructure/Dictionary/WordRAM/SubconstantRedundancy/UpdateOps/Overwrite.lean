/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Query
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.UpdateOps.Frame
import CslibFrontier.Tactic.Realize

/-!
# Deterministic `O(1)` Worst-Case In-Place Value Overwrite (`UpdateOps.Overwrite`)

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Sections 5.3, 5.4, and 5.6). Reuses `Ops.QueryEnv`, `Ops.NodeSubEnv`, `Ops.nodeQuerySubGenProg`,
`Ops.canonical_stageLeaf_ctx`, `Ops.canonical_step_and_dfsProbe`, `Ops.canonical_rootQuery_probe`,
and the single-region write-frame theorems in `UpdateOps.Frame` to implement and verify the
deterministic in-place value overwrite program `overwriteRealGenProg` (`0` `rand` calls).

Given `⟨env, key, val⟩`, `overwriteRealGenProg` routes external key `u : Fin P.univ` to level `1`
via `routeKeyToCoordOneGenProg`, probes the level-`1` root forest, level-`2` node storage, and
(when `3 ≤ depth`) the level-`3` DFS lookup table, and overwrites the matching entry's value in
place (via `rootOverwriteGenProg`, `innerOverwriteGenProg`, or staged `minimapOverwriteGenProg`
followed by `commitLeafHdrGenProg`), acting as a no-op when `u` is absent. Under
`WellFormedPadded`, `Fits w U` (required by `routeKeyToCoordOne_spec`), and `V < 2 ^ w` (required
by `LeafCtxValid` and `nodeQuerySub_spec`), it refines `TreeState.rawOverwrite` in worst-case cost
`≤ overwriteRealCost P`, preserving `rootForestPot` and confining writes to the trinomial scratch
buffer and the unified bitstream (excluding the `clmul` table).

## Main definitions

* `UpdateOps.OverwriteRealArgs`, `UpdateOps.encOverwriteRealArgs`: `62`-word argument bundle
  `(env, key, val)` and faithful register encoding over `Ops.QueryEnv`.
* `UpdateOps.overwriteRealCost`: worst-case memory cost bound for `overwriteRealGenProg`.
* `UpdateOps.overwriteRealGenProg`, `UpdateOps.OverwriteRealPre`: external deterministic in-place
  value overwrite program and its safety domain.

## Main results

* `UpdateOps.realizes_overwriteRealGen`: uniform parameter-free `Realizes .exact` (`work = 0`)
  certificate for `overwriteRealGenProg`.
* `UpdateOps.overwriteReal_spec`: canonical `OverwriteRealPre` and `Memory.FramedTriple`
  specification (`CanonicalCoordPost` refining `st.rawOverwrite scheme (P.embedReal u) vNew` over
  `TreeMemRep` and `WellFormedPadded`, confining writes to the trinomial scratch buffer and unified
  bitstream).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.UpdateOps

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsProbe
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageTable
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage

/-! ## Section 1: Argument Records, Modifies-Set, and Cost Bounds -/

private structure NodeOverwriteSubArgs where
  env : NodeSubEnv
  level : ℕ
  node : ℕ
  key : ℕ
  quot : ℕ
  val : ℕ
  deriving DecidableEq

private word_enc_structure encNodeOverwriteSubArgs : NodeOverwriteSubArgs where
  env : encNodeSubEnv, level : wordWords, node : wordWords, key : wordWords,
  quot : wordWords, val : wordWords

private instance : WordEncoding NodeOverwriteSubArgs := ⟨38, encNodeOverwriteSubArgs⟩

private structure SubOverwriteArgs where
  env : SubQueryEnv
  coord : LevelCoordWord
  val : ℕ
  deriving DecidableEq

private word_enc_structure encSubOverwriteArgs : SubOverwriteArgs where
  env : encSubQueryEnv, coord : encLevelCoordWord, val : wordWords

private instance : WordEncoding SubOverwriteArgs := ⟨48, encSubOverwriteArgs⟩

private structure OverwriteCoordOneArgs where
  env : QueryCoordOneEnv
  coord : LevelCoordWord
  val : ℕ
  deriving DecidableEq

private word_enc_structure encOverwriteCoordOneArgs : OverwriteCoordOneArgs where
  env : encQueryCoordOneEnv, coord : encLevelCoordWord, val : wordWords

private instance : WordEncoding OverwriteCoordOneArgs := ⟨62, encOverwriteCoordOneArgs⟩

/-- `62`-word argument bundle `(env, key, val)` for `overwriteRealGenProg`. -/
structure OverwriteRealArgs where
  /-- External query environment (`60` words). -/
  env : QueryEnv
  /-- External dictionary key `u < U`. -/
  key : ℕ
  /-- Replacement value `vNew < V`. -/
  val : ℕ
  deriving DecidableEq

/-- Faithful `62`-word register encoding of `OverwriteRealArgs`. -/
word_enc_structure encOverwriteRealArgs : OverwriteRealArgs where
  env : encQueryEnv, key : wordWords, val : wordWords

instance : WordEncoding OverwriteRealArgs := ⟨62, encOverwriteRealArgs⟩

private abbrev streamModSet {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ) : Set ℕ :=
  let sb := (canonicalTreeLayout h w base).mm.streamBase
  Set.Ico sb (sb + packedWords (layoutTotalBits h) 1 w)

private abbrev overwriteModSet {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ) : Set ℕ :=
  Set.Ico base (base + scratchWords (canonicalSchedule h) w) ∪ streamModSet h w base

private def stepAndOverwriteDfsCost (P : TreeSchedule) : ℕ :=
  96 + (routerRoundCostBound P 2 P.cap + idCompressorCostBound P 3 P.cap) + 122

private def overwriteSub2Cost (P : TreeSchedule) : ℕ :=
  96 + (routerRoundCostBound P 1 P.cap + idCompressorCostBound P 2 P.cap) +
    (54 + if 3 ≤ P.depth then stepAndOverwriteDfsCost P else 58)

private def overwriteCoordOneCost (P : TreeSchedule) : ℕ :=
  270 + max 274 (overwriteSub2Cost P)

/-- Worst-case memory cost bound for `overwriteRealGenProg`: level-`0 → 1` routing, level-`1` root
lookup (`≤ 270`), and the maximum of a level-`1` root overwrite (`≤ 274`) and the sub-root path
(level-`1 → 2` step, level-`2` lookup `≤ 54`, and either a level-`2` overwrite `≤ 58` or, when
`3 ≤ P.depth`, the level-`2 → 3` step, DFS probe `≤ 10`, candidate lookup `≤ 54`, and candidate
overwrite `≤ 58`). -/
@[expose] def overwriteRealCost (P : TreeSchedule) : ℕ :=
  96 + (routerRoundCostBound P 0 P.cap + idCompressorCostBound P 1 P.cap) +
    (270 + max 274 (96 + (routerRoundCostBound P 1 P.cap + idCompressorCostBound P 2 P.cap) +
      (54 + if 3 ≤ P.depth then
        96 + (routerRoundCostBound P 2 P.cap + idCompressorCostBound P 3 P.cap) + 122
      else 58)))

/-! ## Section 2: Shared Private Framing and Overwrite-Reduction Helpers -/

private theorem forest_ico_subset_stream {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let sb := (canonicalTreeLayout h w base).mm.streamBase
    Set.Ico sb (sb + packedWords (forestBitOffOf (canonicalSchedule h)) 1 w) ⊆
      streamModSet h w base :=
  Set.Ico_subset_Ico_right (Nat.add_le_add_left
    (packedWords_mono (canonical_workTmpHdr_bounds h).2.le le_rfl) _)

private theorem frame_clmul_stream {U V n R p_min q_min p_max q_max w base c : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s : Memory.State}
    {p : Memory.Prog Unit} {Q : Unit → Memory.State → Prop}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hcl : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w s.mem)
    (hft : Memory.FramedTriple w s p c (streamModSet h w base) Q) :
    Memory.FramedTriple w s p c (streamModSet h w base) fun r t =>
      Q r t ∧ ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
        (clmulChunkBits (canonicalSchedule h).cap) w t.mem := by
  let tl := canonicalTreeLayout h w base
  have hrdy := canonical_seedEvalReady_forest h hU hfr hcl
  exact hft.frame_mem (D := Set.Ico tl.dfs.sc.clmulBase tl.mm.streamBase)
    (R := ClmulTabRep tl.dfs.sc.clmulBase (clmulChunkBits (canonicalSchedule h).cap) w) hcl
    (fun _ _ heq hc => hc.congr (Nat.zero_lt_of_lt hrdy.h2bTri_lt)
      fun a ha1 ha2 => (heq a ⟨ha1, ha2⟩).symm)
    (Set.disjoint_left.mpr fun _ hs hd => Nat.not_le.mpr hd.2 hs.1)
    (fun _ hd => hd.2.trans_le hrdy.hfr_cl)

private theorem nested_hit_branch {w c f q e : ℕ} {s : Memory.State} {M : Set ℕ}
    {Q : Unit → Memory.State → Prop} {pHit pMiss : Memory.Prog Unit}
    (hHit : f = 1 ∧ q = e → Memory.FramedTriple w s pHit c M Q)
    (hMiss : ¬(f = 1 ∧ q = e) → Memory.FramedTriple w s pMiss c M Q) :
    Memory.FramedTriple w s
      (if f = 1 then if q = e then pHit else pMiss else pMiss) c M Q := by
  by_cases hf : f = 1
  · rw [ite_eq_left hf]
    by_cases hq : q = e
    · exact ite_eq_left hq ▸ hHit ⟨hf, hq⟩
    · exact ite_eq_right hq ▸ hMiss fun h => hq h.2
  · exact ite_eq_right hf ▸ hMiss fun h => hf h.1

private theorem overwrite_of_hit {P : TreeSchedule}
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwfp : st.WellFormedPadded scheme d storeLvl) {ℓ vHit : ℕ}
    (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) {x : Fin P.paddedUniv}
    (hhit : storeLvl x = ℓ ∧ (d x).map Fin.val = some vHit) (vNew : Fin P.valBound) :
    st.seeds.idAt ℓ h1 hℓ x ∈ st.nodeDom ℓ h1 hℓ (st.seeds.nodeAt ℓ hℓ x) ∧
    st.rawOverwrite scheme x vNew =
      st.overwriteAtNode scheme ℓ h1 hℓ (st.seeds.nodeAt ℓ hℓ x)
        (st.seeds.idAt ℓ h1 hℓ x) (st.seeds.quotAt ℓ h1 hℓ x, vNew) := by
  obtain ⟨hsl, hmap⟩ := hhit
  obtain ⟨_, hvx, _⟩ := Option.map_eq_some_iff.mp hmap
  have hx : x ∈ P.paddedDom d := (P.mem_paddedDom_iff d x).mpr (hvx ▸ rfl)
  refine ⟨?_, ?_⟩
  · rw [hwfp.dom_eq ℓ h1 hℓ]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨hx, rfl⟩, hsl⟩)
  · have hcast : ∀ (m : ℕ) (hlo : 1 ≤ m) (hhi : m ≤ P.depth), m = ℓ →
        st.overwriteAtNode scheme m hlo hhi (st.seeds.nodeAt m hhi x)
          (st.seeds.idAt m hlo hhi x) (st.seeds.quotAt m hlo hhi x, vNew) =
        st.overwriteAtNode scheme ℓ h1 hℓ (st.seeds.nodeAt ℓ hℓ x)
          (st.seeds.idAt ℓ h1 hℓ x) (st.seeds.quotAt ℓ h1 hℓ x, vNew) :=
      fun | _, _, _, rfl => rfl
    exact (TreeSchedule.TreeState.rawOverwrite_eq_overwriteAtNode hwfp hx vNew).trans
      (hcast _ _ _ hsl)

private theorem nodeQueryResult_hit_or_miss {P : TreeSchedule}
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwfp : st.WellFormedPadded scheme d storeLvl) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (x : Fin P.paddedUniv) {r : MinimapQueryResult}
    (hr : r = nodeQueryResultOf
      (st.nodeQuery scheme ℓ h1 hℓ (st.seeds.nodeAt ℓ hℓ x) (st.seeds.idAt ℓ h1 hℓ x))) :
    (r.found = 1 ∧ r.quot = (st.seeds.quotAt ℓ h1 hℓ x).val →
      storeLvl x = ℓ ∧ (d x).map Fin.val = some r.val) ∧
    (¬(r.found = 1 ∧ r.quot = (st.seeds.quotAt ℓ h1 hℓ x).val) → storeLvl x ≠ ℓ) :=
  nodeQuery_hit_or_miss hwfp h1 hℓ x
    (fun hq => congrArg MinimapQueryResult.found (hq ▸ hr))
    (fun _ _ hq => ⟨congrArg MinimapQueryResult.found (hq ▸ hr),
      congrArg MinimapQueryResult.quot (hq ▸ hr), congrArg MinimapQueryResult.val (hq ▸ hr)⟩)

private theorem rawOverwrite_eq_self_of_eq_none {P : TreeSchedule}
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwfp : st.WellFormedPadded scheme d storeLvl) {x : Fin P.paddedUniv}
    (hd0 : d x = none) (vNew : Fin P.valBound) :
    st.rawOverwrite scheme x vNew = st :=
  TreeSchedule.TreeState.rawOverwrite_eq_self_of_notMem hwfp
    (mt (P.mem_paddedDom_iff d x).mp (Option.not_isSome_iff_eq_none.mpr hd0)) vNew

/-! ## Section 3: Uniform Non-Root Node Overwrite (`nodeOverwriteSubGenProg`) -/

private def nodeOverwriteSubGenProg (a : NodeOverwriteSubArgs) : Memory.Prog Unit :=
  if a.level < a.env.ls.depth then do
    let ie ← buildNodeInnerEnvGenProg ((a.env.ip, a.level), a.node)
    innerOverwriteGenProg (ie, (a.key, (a.quot, a.val)))
  else do
    stageLeafHdrGenProg (a.env.ls, a.node)
    let slotsOff := a.env.ls.leafSlotsBaseOff + a.node * (a.env.ls.mm.nLeaf * a.env.sp.memBits)
    minimapOverwriteGenProg
      (⟨a.env.ls.mm, a.env.sp, ⟨a.env.ls.workTmpHdrOff, slotsOff⟩⟩, ⟨a.key, a.quot, a.val⟩)
    commitLeafHdrGenProg (a.env.ls, a.node)

private structure NodeOverwriteSubPre (w : ℕ) (a : NodeOverwriteSubArgs)
    (s : Memory.State) : Prop where
  level_ge : 2 ≤ a.level
  level_le : a.level ≤ a.env.ls.depth
  inner_pre : a.level < a.env.ls.depth →
    BuildNodeInnerEnvPre w ((a.env.ip, a.level), a.node) s ∧
    InnerQueryPre w
      ((Memory.spec 0).clientResult s
        (buildNodeInnerEnvGenProg ((a.env.ip, a.level), a.node)), a.key) s
  leaf_pre : ¬ a.level < a.env.ls.depth →
    let slotsOff := leafSlotsBitOff a.env.ls a.env.sp.memBits a.node
    let s₁ := (Memory.spec 0).clientState s (stageLeafHdrGenProg (a.env.ls, a.node))
    let moArg : MinimapLeafCtx × LeafEntry :=
      (⟨a.env.ls.mm, a.env.sp, ⟨a.env.ls.workTmpHdrOff, slotsOff⟩⟩, ⟨a.key, a.quot, a.val⟩)
    StageLeafHdrPre w (a.env.ls, a.node) s ∧
    Fits w (a.env.ls.mm.nLeaf * a.env.sp.memBits) ∧
    Fits w slotsOff ∧
    MinimapOverwritePre w moArg s₁ ∧
    CommitLeafHdrPre w (a.env.ls, a.node)
      ((Memory.spec 0).clientState s₁ (minimapOverwriteGenProg moArg))

private theorem realizes_nodeOverwriteSubGen :
    Realizes .exact nodeOverwriteSubGenProg WordEncoding.encode WordEncoding.encode
      NodeOverwriteSubPre (fun _ _ => 0) := by
  realize [realizes_buildNodeInnerEnvGen, realizes_innerOverwriteGen, realizes_stageLeafHdrGen,
    realizes_minimapOverwriteGen, realizes_commitLeafHdrGen]
  all_goals
    first
    | (obtain ⟨hbi, hiq⟩ := h.inner_pre ‹_›
       try rw [(buildNodeInnerEnv_state_and_cost d.env.ip d.level d.node s).1]
       first | exact hbi | exact hiq)
    | (obtain ⟨hst, hfit_sl, hfit_off, hmo, hcl⟩ := h.leaf_pre ‹_›
       dsimp only [leafSlotsBitOff] at hfit_off hmo hcl
       first | exact hst | exact hfit_sl | exact hfit_off | exact hmo | exact hcl)

private theorem nodeOverwriteSub_inner_spec
    {U V n R p_min q_min p_max q_max w base padCard ℓ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V < 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (h2 : 2 ≤ ℓ) (hlt : ℓ < (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ))
    (k : Fin (2 ^ (canonicalSchedule h).idBits ℓ))
    (hk : k ∈ st.nodeDom ℓ (Nat.one_le_of_lt h2) hlt.le u)
    (q : Fin ((canonicalSchedule h).quotUniv ℓ))
    (v : Fin (canonicalSchedule h).valBound) :
    let tl := canonicalTreeLayout h w base
    let arg : NodeOverwriteSubArgs := ⟨nodeSubEnvOf tl, ℓ, u.val, k.val, q.val, v.val⟩
    NodeOverwriteSubPre w arg s ∧
    Memory.FramedTriple w s (nodeOverwriteSubGenProg arg) 58 (streamModSet h w base)
      (CanonicalCoordPost h w base padCard scheme
        (st.overwriteAtNode scheme ℓ (Nat.one_le_of_lt h2) hlt.le u k (q, v)) s ()) := by
  intro tl arg
  have hrdy := canonical_seedEvalReady h hU hV.le hfr hrep.clmulRep
  obtain ⟨⟨_, _, hnq_in, _⟩, _⟩ := nodeQuerySub_spec hU hV hfr hwf hrep h2 hlt.le u k
  obtain ⟨_, hbi_st, hbi_vh, hbi_mc, hbi_res, hmbd, hpbd⟩ :=
    buildNodeInnerEnv_canonical_spec hU hV.le hfr hrep h2 hlt u
  obtain ⟨hwth_fbo, hfbo_tb⟩ := canonical_workTmpHdr_bounds h
  set ie := nodeInnerTableEnv h w tl.mm.streamBase ℓ u.val
  have hk_in : k ∈ (st.inner ℓ h2 hlt u).table.tableMeta.dom :=
    st.nodeDom_inner (Nat.one_le_of_lt h2) h2 hlt hlt.le u ▸ hk
  have hmbd_tb : ie.metaBitOff < layoutTotalBits h := by omega
  have hbi_ft : Memory.FramedTriple w s (buildNodeInnerEnvGenProg ((innerParamsOf tl, ℓ), u.val))
      48 ∅ fun ie' t => ie' = ie ∧ t = s :=
    framedTriple_iff_realization.mpr
      ⟨hbi_vh, hbi_mc.le, hbi_st.symm ▸ Memory.Modifies.refl ∅ s, ⟨hbi_res, hbi_st⟩⟩
  have hio_ft := frame_clmul_stream hU hfr hrep.clmulRep
    ((innerOverwrite_framedTriple rfl hwf (hrep.innerRep ℓ h2 hlt u) hmbd_tb hpbd hrdy.hfr_st
      k q v hk_in).wellFormed hwf)
  refine ⟨⟨h2, hlt.le, hnq_in, fun hge => absurd hlt hge⟩, ?_⟩
  dsimp only [nodeOverwriteSubGenProg, arg]
  rw [ite_eq_left (show ℓ < (nodeSubEnvOf tl).ls.depth from hlt)]
  refine hbi_ft.call_eq (c₂ := 10) (Set.empty_subset _) ?_
  refine hio_ft.mono le_rfl fun _ _ ⟨⟨⟨hfr', hir', hframe⟩, hwf'⟩, hcl'⟩ => ?_
  let nd' := { (st.inner ℓ h2 hlt u) with
    table := (st.inner ℓ h2 hlt u).table.overwrite k (q, v) hk_in }
  obtain ⟨hrep', hpot'⟩ :=
    treeMemRep_of_innerPayload_write hU hrep hcl' h2 hlt u nd' rfl rfl hir' hframe
  exact ⟨rfl, hfr', hwf',
    (st.overwriteAtNode_inner_of_mem scheme h2 hlt u k (q, v) hk_in).symm ▸ hrep', hpot'⟩

private theorem nodeOverwriteSub_leaf_spec
    {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V < 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth))
    (k : Fin (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth))
    (hk : k ∈ st.nodeDom (canonicalSchedule h).depth
      (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) le_rfl u)
    (q : Fin ((canonicalSchedule h).quotUniv (canonicalSchedule h).depth))
    (v : Fin (canonicalSchedule h).valBound) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : NodeOverwriteSubArgs := ⟨nodeSubEnvOf tl, P.depth, u.val, k.val, q.val, v.val⟩
    NodeOverwriteSubPre w arg s ∧
    Memory.FramedTriple w s (nodeOverwriteSubGenProg arg) 58 (streamModSet h w base)
      (CanonicalCoordPost h w base padCard scheme
        (st.overwriteAtNode scheme P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl u k (q, v))
        s ()) := by
  intro P tl arg
  have r := canonical_region_order h
  have hrdy := canonical_seedEvalReady h hU hV.le hfr hrep.clmulRep
  obtain ⟨hsl_pre, hst_ft, hpost₁, hc⟩ := canonical_stageLeaf_ctx hU hV hfr hwf hrep u
  have hfr₁ : base + totalSpaceWords h w ≤ _ := hpost₁.frontier_eq ▸ hfr
  have hk_leaf : k ∈ (st.leaves u).dom :=
    st.nodeDom_depth (Nat.one_le_of_lt P.two_le_depth) le_rfl u ▸ hk
  have hdisj : tl.wl.workTmpHdrOff + tl.mm.hdrBits ≤
      leafSlotsBitOff tl.leafStageEnv tl.sp.memBits u.val :=
    r.wth_fbo.le.trans (r.fbo_pay.trans (r.pay_sl.trans (Nat.le_add_right _ _)))
  have hmo_ft := frame_clmul_stream hU hfr₁ hpost₁.rep.clmulRep
    (minimapOverwrite_framedTriple hc (Or.inl hdisj) hpost₁.wf k hk_leaf q v)
  obtain ⟨_, _, _, ⟨hmo_fr, hmo_wf, hmo_leaf, hmo_frame⟩, hcl₂⟩ :=
    framedTriple_iff_realization.mp hmo_ft
  let ln' := (st.leaves u).overwrite scheme k (q, v)
  have hfv : (finProdFinEquiv (q, v)).val = q.val * P.valBound + v.val := by
    rw [finProdFinEquiv_apply_val, Nat.add_comm, Nat.mul_comm]
  have hov_eq : ∀ (a b : ℕ) (ha : a < P.quotUniv P.depth * P.valBound)
      (hb : b < P.quotUniv P.depth * P.valBound), a = b →
      Minimap.overwrite le_rfl scheme (st.leaves u).toFixedEncoded k a ha =
        Minimap.overwrite le_rfl scheme (st.leaves u).toFixedEncoded k b hb :=
    fun | _, _, _, _, rfl => rfl
  have henc : ln'.toFixedEncoded = Minimap.overwrite le_rfl scheme (st.leaves u).toFixedEncoded k
      (q.val * P.valBound + v.val) (hfv ▸ (finProdFinEquiv (q, v)).isLt) :=
    hov_eq _ _ (finProdFinEquiv (q, v)).isLt _ hfv
  obtain ⟨hcm_pre, hcm_ft⟩ := commitLeaf_canonical_spec hU (hmo_fr ▸ hfr₁) hmo_wf hpost₁.rep hcl₂
    u ln' rfl rfl (henc.symm ▸ hmo_leaf)
    (fun o wd hwd _ _ hds => hmo_frame o wd (hwd.imp id (fun ha => r.wth_fbo.le.trans ha)) hds)
  have hsub := forest_ico_subset_stream (w := w) (base := base) h
  refine ⟨⟨P.two_le_depth, le_rfl, fun hlt => absurd hlt (lt_irrefl _), fun _ => ⟨hsl_pre,
    hrdy.hfit_tb.of_le ((Nat.le_add_left _ _).trans hc.slots_bd),
    hrdy.hfit_tb.of_le ((Nat.le_add_right _ _).trans hc.slots_bd),
    ⟨layoutTotalBits h, P.quotUniv P.depth, scheme, (st.leaves u).toFixedEncoded,
      hc, q.isLt, v.isLt, k.isLt, hrdy.hfit_tb⟩, hcm_pre⟩⟩, ?_⟩
  dsimp only [nodeOverwriteSubGenProg, arg]
  rw [ite_eq_right (show ¬ P.depth < (nodeSubEnvOf tl).ls.depth from lt_irrefl _)]
  refine (hst_ft.seq (c₂ := 34) hsub (hmo_ft.seq (c₂ := 12) subset_rfl
    (hcm_ft.frame_mono hsub))).mono (by decide) fun _ _ hp =>
      hpost₁.trans ⟨rfl, hp.frontier_eq.trans hmo_fr, hp.wf,
        (st.overwriteAtNode_depth_of_mem scheme u k (q, v) hk_leaf).symm ▸ hp.rep,
        hp.pot_eq⟩

private theorem nodeOverwriteSub_spec
    {U V n R p_min q_min p_max q_max w base padCard ℓ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V < 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ))
    (k : Fin (2 ^ (canonicalSchedule h).idBits ℓ))
    (hk : k ∈ st.nodeDom ℓ (Nat.one_le_of_lt h2) hℓ u)
    (q : Fin ((canonicalSchedule h).quotUniv ℓ))
    (v : Fin (canonicalSchedule h).valBound) :
    let tl := canonicalTreeLayout h w base
    let arg : NodeOverwriteSubArgs := ⟨nodeSubEnvOf tl, ℓ, u.val, k.val, q.val, v.val⟩
    NodeOverwriteSubPre w arg s ∧
    Memory.FramedTriple w s (nodeOverwriteSubGenProg arg) 58 (streamModSet h w base)
      (CanonicalCoordPost h w base padCard scheme
        (st.overwriteAtNode scheme ℓ (Nat.one_le_of_lt h2) hℓ u k (q, v)) s ()) := by
  by_cases hlt : ℓ < (canonicalSchedule h).depth
  · exact nodeOverwriteSub_inner_spec hU hV hfr hwf hrep h2 hlt u k hk q v
  · obtain rfl : ℓ = (canonicalSchedule h).depth := by omega
    exact nodeOverwriteSub_leaf_spec hU hV hfr hwf hrep u k hk q v

/-! ## Section 4: Level-3 DFS Step and Conditional Overwrite (`stepAndOverwriteDfsGenProg`) -/

private def stepAndOverwriteDfsGenProg (a : SubOverwriteArgs) : Memory.Prog Unit := do
  let c3 ← stepGlobalCoordFwdGenProg ⟨a.env.descEnv, 2, a.coord⟩
  let r ← dfsProbeGenProg ⟨a.env.dfsEnv, c3.node, c3.id, c3.quot⟩
  if r.level = 0 then
    pure ()
  else
    let res ← nodeQuerySubGenProg ⟨a.env.ns, r.level, r.node, r.id⟩
    if res.found = 1 then
      if res.quot = r.quot then
        nodeOverwriteSubGenProg ⟨a.env.ns, r.level, r.node, r.id, r.quot, a.val⟩
      else pure ()
    else pure ()

private structure StepAndOverwriteDfsPre (w : ℕ) (a : SubOverwriteArgs)
    (s : Memory.State) : Prop where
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
    let qprog := nodeQuerySubGenProg ⟨a.env.ns, r.level, r.node, r.id⟩
    let res := (Memory.spec 0).clientResult s1 qprog
    let s2 := (Memory.spec 0).clientState s1 qprog
    r.level ≠ 0 →
      NodeQuerySubPre w ⟨a.env.ns, r.level, r.node, r.id⟩ s1 ∧
      (res.found = 1 ∧ res.quot = r.quot →
        NodeOverwriteSubPre w ⟨a.env.ns, r.level, r.node, r.id, r.quot, a.val⟩ s2)

private theorem realizes_stepAndOverwriteDfsGen :
    Realizes .exact stepAndOverwriteDfsGenProg WordEncoding.encode WordEncoding.encode
      StepAndOverwriteDfsPre (fun _ _ => 0) := by
  realize [realizes_stepGlobalCoordFwdGen, realizes_dfsProbeGen, realizes_nodeQuerySubGen,
    realizes_nodeOverwriteSubGen]
  all_goals
    obtain ⟨⟨_, _, hw1, _⟩, _⟩ := h.step_pre
    have h2w : 2 < 2 ^ w :=
      Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos hw1)
    try rw [clientState_dfsProbeGenProg] at *
    first
    | exact h.step_pre
    | exact h.probe_pre
    | exact (h.hit_pre ‹_›).1
    | exact (h.hit_pre ‹_›).2 ⟨‹_›, ‹_›⟩
    | exact h2w
    | exact Nat.lt_of_succ_lt h2w

private theorem stepAndOverwriteDfs_spec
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
    (hm1 : storeLvl x ≠ 1) (hm2 : storeLvl x ≠ 2)
    (vNew : Fin (canonicalSchedule h).valBound) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let c2 := st.seeds.levelCoordEquiv 2 (by decide) (Nat.le_of_succ_le h3) x
    let arg : SubOverwriteArgs :=
      ⟨subQueryEnvOf tl, ⟨c2.node.val, c2.id.val, c2.quot.val⟩, vNew.val⟩
    StepAndOverwriteDfsPre w arg s ∧
    Memory.FramedTriple w s (stepAndOverwriteDfsGenProg arg) (stepAndOverwriteDfsCost P)
      (overwriteModSet h w base)
      (CanonicalCoordPost h w base padCard scheme (st.rawOverwrite scheme x vNew) s ()) := by
  intro P tl c2 arg
  obtain ⟨hsf_pre, hdp_pre, hsf_post, hrun, hdp_cases⟩ :=
    canonical_step_and_dfsProbe hU hfr hwf hrep h3 x
  have hfr1 : base + totalSpaceWords h w ≤ _ := hsf_post.frontier_eq ▸ hfr
  have hdp_env : (subQueryEnvOf tl).dfsEnv = tl.dfs := rfl
  rcases hdp_cases with ⟨hj0, hmiss⟩ | ⟨hj3, hjd, hu_eq, hid_eq, hq_eq, hmem⟩
  · have hraw := rawOverwrite_eq_self_of_eq_none hwfp
      (eq_none_of_misses_ge3 hwfp x hm1 hm2 hmiss) vNew
    refine ⟨⟨hsf_pre, ?_, ?_⟩, ?_⟩
    · dsimp only [arg]
      rwa [hsf_post.result_eq]
    · dsimp only [arg]
      rw [hsf_post.result_eq]
      exact fun hne => absurd hj0 hne
    · dsimp only [stepAndOverwriteDfsGenProg, arg, stepAndOverwriteDfsCost]
      refine hrun (c := 112) _ Set.subset_union_left ?_
      rw [ite_eq_left hj0]
      exact (Memory.FramedTriple.pure ⟨rfl, hsf_post.frontier_eq, hsf_post.wf,
        hraw.symm ▸ hsf_post.rep, hsf_post.pot_eq⟩).mono (Nat.zero_le 112) fun _ _ hp => hp
  · have h1j := Nat.le_trans (by decide : 1 ≤ 3) hj3
    have h2j := Nat.le_of_succ_le hj3
    obtain ⟨hnq_pre, hnq_ft⟩ := nodeQuerySub_spec hU hV hfr1 hsf_post.wf hsf_post.rep
      h2j hjd (st.seeds.nodeAt _ hjd x) (st.seeds.idAt _ h1j hjd x)
    obtain ⟨_, _, _, hnq_post⟩ := framedTriple_iff_realization.mp hnq_ft
    have hpost2 := hsf_post.trans hnq_post
    obtain ⟨hno_pre, hno_ft⟩ := nodeOverwriteSub_spec hU hV (hnq_post.frontier_eq ▸ hfr1)
      hnq_post.wf hnq_post.rep h2j hjd _ _ hmem (st.seeds.quotAt _ h1j hjd x) vNew
    obtain ⟨hhit_d, hmiss_lvl⟩ :=
      nodeQueryResult_hit_or_miss hwfp h1j hjd x hnq_post.result_eq
    refine ⟨⟨hsf_pre, ?_, ?_⟩, ?_⟩
    · dsimp only [arg]
      rwa [hsf_post.result_eq]
    · dsimp only [arg]
      rw [hsf_post.result_eq, hdp_env]
      dsimp only
      rw [← hu_eq, ← hid_eq, ← hq_eq]
      exact fun _ => ⟨hnq_pre, fun _ => hno_pre⟩
    · dsimp only [stepAndOverwriteDfsGenProg, arg, stepAndOverwriteDfsCost]
      refine hrun (c := 112) _ Set.subset_union_left ?_
      rw [ite_eq_right (Nat.ne_of_gt h1j), ← hu_eq, ← hid_eq, ← hq_eq]
      refine hnq_ft.seq (c₂ := 58) ((forest_ico_subset_stream h).trans Set.subset_union_right)
        (nested_hit_branch (fun hhit => ?_) fun hnot => ?_)
      · obtain ⟨_, hraw⟩ := overwrite_of_hit hwfp h1j hjd (hhit_d hhit) vNew
        exact (hno_ft.frame_mono Set.subset_union_right).mono le_rfl fun _ _ hp =>
          hpost2.trans ⟨rfl, hp.frontier_eq, hp.wf, hraw.symm ▸ hp.rep, hp.pot_eq⟩
      · have hraw := TreeSchedule.TreeState.rawOverwrite_eq_self_of_notMem hwfp
          (fun hx => hmiss_lvl hnot (storeLvl_eq_of_mem_nodeDom hwfp h1j hjd hx hmem)) vNew
        exact (Memory.FramedTriple.pure ⟨rfl, hpost2.frontier_eq, hpost2.wf,
          hraw.symm ▸ hpost2.rep, hpost2.pot_eq⟩).mono (Nat.zero_le 58) fun _ _ hp => hp

/-! ## Section 5: Sub-Root Overwrite (`overwriteSub2GenProg`) -/

private def overwriteSub2GenProg (a : SubOverwriteArgs) : Memory.Prog Unit := do
  let c2 ← stepGlobalCoordFwdGenProg ⟨a.env.descEnv, 1, a.coord⟩
  let res2 ← nodeQuerySubGenProg ⟨a.env.ns, 2, c2.node, c2.id⟩
  if res2.found = 1 then
    if res2.quot = c2.quot then
      nodeOverwriteSubGenProg ⟨a.env.ns, 2, c2.node, c2.id, c2.quot, a.val⟩
    else if 3 ≤ a.env.ns.ls.depth then
      stepAndOverwriteDfsGenProg ⟨a.env, c2, a.val⟩
    else pure ()
  else if 3 ≤ a.env.ns.ls.depth then
    stepAndOverwriteDfsGenProg ⟨a.env, c2, a.val⟩
  else pure ()

private structure OverwriteSub2Pre (w : ℕ) (a : SubOverwriteArgs) (s : Memory.State) : Prop where
  step_pre : StepGlobalCoordFwdPre w ⟨a.env.descEnv, 1, a.coord⟩ s
  level2_pre :
    let prog := stepGlobalCoordFwdGenProg ⟨a.env.descEnv, 1, a.coord⟩
    let c2 := (Memory.spec 0).clientResult s prog
    let s1 := (Memory.spec 0).clientState s prog
    NodeQuerySubPre w ⟨a.env.ns, 2, c2.node, c2.id⟩ s1
  hit_pre :
    let prog := stepGlobalCoordFwdGenProg ⟨a.env.descEnv, 1, a.coord⟩
    let c2 := (Memory.spec 0).clientResult s prog
    let s1 := (Memory.spec 0).clientState s prog
    let qprog := nodeQuerySubGenProg ⟨a.env.ns, 2, c2.node, c2.id⟩
    let res2 := (Memory.spec 0).clientResult s1 qprog
    let s2 := (Memory.spec 0).clientState s1 qprog
    res2.found = 1 ∧ res2.quot = c2.quot →
      NodeOverwriteSubPre w ⟨a.env.ns, 2, c2.node, c2.id, c2.quot, a.val⟩ s2
  dfs_pre :
    let prog := stepGlobalCoordFwdGenProg ⟨a.env.descEnv, 1, a.coord⟩
    let c2 := (Memory.spec 0).clientResult s prog
    let s1 := (Memory.spec 0).clientState s prog
    let qprog := nodeQuerySubGenProg ⟨a.env.ns, 2, c2.node, c2.id⟩
    let res2 := (Memory.spec 0).clientResult s1 qprog
    let s2 := (Memory.spec 0).clientState s1 qprog
    ¬(res2.found = 1 ∧ res2.quot = c2.quot) → 3 ≤ a.env.ns.ls.depth →
      StepAndOverwriteDfsPre w ⟨a.env, c2, a.val⟩ s2

private theorem realizes_overwriteSub2Gen :
    Realizes .exact overwriteSub2GenProg WordEncoding.encode WordEncoding.encode
      OverwriteSub2Pre (fun _ _ => 0) := by
  realize [realizes_stepGlobalCoordFwdGen, realizes_nodeQuerySubGen, realizes_nodeOverwriteSubGen,
    realizes_stepAndOverwriteDfsGen]
  all_goals
    obtain ⟨⟨_, _, hw1, _⟩, _⟩ := h.step_pre
    have h3w : 3 < 2 ^ w :=
      Nat.lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos hw1)
    first
    | exact h.step_pre
    | exact h.level2_pre
    | exact h.hit_pre ⟨‹_›, ‹_›⟩
    | exact h.dfs_pre (fun hh => absurd hh.1 ‹_›) (Nat.le_of_not_lt ‹_›)
    | exact h.dfs_pre (fun hh => absurd hh.2 ‹_›) (Nat.le_of_not_lt ‹_›)
    | exact h3w
    | exact Nat.lt_of_succ_lt h3w
    | exact Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h3w)

private theorem overwriteSub2_spec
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
    (hm1 : storeLvl x ≠ 1) (vNew : Fin (canonicalSchedule h).valBound) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let c1 := st.seeds.levelCoordEquiv 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) x
    let arg : SubOverwriteArgs :=
      ⟨subQueryEnvOf tl, ⟨c1.node.val, c1.id.val, c1.quot.val⟩, vNew.val⟩
    OverwriteSub2Pre w arg s ∧
    Memory.FramedTriple w s (overwriteSub2GenProg arg) (overwriteSub2Cost P)
      (overwriteModSet h w base)
      (CanonicalCoordPost h w base padCard scheme (st.rawOverwrite scheme x vNew) s ()) := by
  intro P tl c1 arg
  have h2_le : 2 ≤ P.depth := P.two_le_depth
  obtain ⟨hsf_pre, hsf_ft, hfr1⟩ := canonical_step_fwd hU hfr hwf hrep (m := 1) le_rfl h2_le x
  obtain ⟨_, _, _, hsf_post⟩ := framedTriple_iff_realization.mp hsf_ft
  set c2 := st.seeds.levelCoordEquiv 2 (by decide) h2_le x
  have hc2_n : c2.node = st.seeds.nodeAt 2 h2_le x :=
    st.seeds.levelCoordEquiv_node (by decide) h2_le x
  obtain ⟨hnq_pre, hnq_ft⟩ := nodeQuerySub_spec hU hV hfr1 hsf_post.wf hsf_post.rep le_rfl h2_le
    c2.node c2.id
  obtain ⟨_, _, _, hnq_post⟩ := framedTriple_iff_realization.mp hnq_ft
  have hpost2 := hsf_post.trans hnq_post
  have hfr2 : base + totalSpaceWords h w ≤ _ := hnq_post.frontier_eq ▸ hfr1
  have hres2 := hnq_post.result_eq.trans (congrArg
    (fun u => nodeQueryResultOf (st.nodeQuery scheme 2 (by decide) h2_le u c2.id)) hc2_n)
  obtain ⟨hhit_d, hmiss_lvl⟩ := nodeQueryResult_hit_or_miss hwfp (by decide) h2_le x hres2
  have h58 : 58 ≤ if 3 ≤ P.depth then stepAndOverwriteDfsCost P else 58 := by
    dsimp only [stepAndOverwriteDfsCost]
    split_ifs <;> omega
  refine ⟨?_, ?_⟩
  · refine ⟨hsf_pre, ?_, ?_, ?_⟩ <;> dsimp only [arg] <;> rw [hsf_post.result_eq]
    · exact hnq_pre
    · intro hhit2
      obtain ⟨hmem, _⟩ := overwrite_of_hit hwfp (by decide) h2_le (hhit_d hhit2) vNew
      exact (nodeOverwriteSub_spec hU hV hfr2 hnq_post.wf hnq_post.rep le_rfl h2_le
        c2.node c2.id (hc2_n.symm ▸ hmem) c2.quot vNew).1
    · intro hnot h3
      exact (stepAndOverwriteDfs_spec hU hV hfr2 hnq_post.wf hnq_post.rep hwfp h3 x hm1
        (hmiss_lvl hnot) vNew).1
  · dsimp only [overwriteSub2GenProg, arg, overwriteSub2Cost]
    refine hsf_ft.seq Set.subset_union_left ?_
    rw [hsf_post.result_eq]
    refine hnq_ft.seq ((forest_ico_subset_stream h).trans Set.subset_union_right)
      (nested_hit_branch (fun hhit2 => ?_) fun hnot => ?_)
    · obtain ⟨hmem, hraw⟩ := overwrite_of_hit hwfp (by decide) h2_le (hhit_d hhit2) vNew
      rw [← hc2_n] at hraw
      exact ((nodeOverwriteSub_spec hU hV hfr2 hnq_post.wf hnq_post.rep le_rfl h2_le
        c2.node c2.id (hc2_n.symm ▸ hmem) c2.quot vNew).2.frame_mono Set.subset_union_right).mono
        h58 fun _ _ hp => hpost2.trans ⟨rfl, hp.frontier_eq, hp.wf,
          hraw.symm ▸ hp.rep, hp.pot_eq⟩
    · by_cases h3 : 3 ≤ P.depth
      · rw [ite_eq_left (show 3 ≤ (subQueryEnvOf tl).ns.ls.depth from h3), ite_eq_left h3]
        exact (stepAndOverwriteDfs_spec hU hV hfr2 hnq_post.wf hnq_post.rep hwfp h3 x hm1
          (hmiss_lvl hnot) vNew).2.mono le_rfl fun _ _ hp => hpost2.trans hp
      · have hraw := rawOverwrite_eq_self_of_eq_none hwfp
          (eq_none_of_misses_ge3 hwfp x hm1 (hmiss_lvl hnot)
            fun _ h1 h2 => absurd (h1.trans h2) h3) vNew
        rw [ite_eq_right (show ¬3 ≤ (subQueryEnvOf tl).ns.ls.depth from h3), ite_eq_right h3]
        exact (Memory.FramedTriple.pure ⟨rfl, hpost2.frontier_eq, hpost2.wf,
          hraw.symm ▸ hpost2.rep, hpost2.pot_eq⟩).mono (Nat.zero_le 58) fun _ _ hp => hp

/-! ## Section 6: Level-1 Coordinate Overwrite (`overwriteCoordOneGenProg`) -/

private def overwriteCoordOneGenProg (a : OverwriteCoordOneArgs) : Memory.Prog Unit := do
  let r1 ← rootQueryGenProg (a.env.fe, (a.coord.node, a.coord.id))
  if r1.hitFlag = 1 then
    if r1.quot = a.coord.quot then
      rootOverwriteGenProg (a.env.fe, ⟨a.coord.node, a.coord.id, a.coord.quot, a.val⟩)
    else overwriteSub2GenProg ⟨a.env.sub, a.coord, a.val⟩
  else overwriteSub2GenProg ⟨a.env.sub, a.coord, a.val⟩

private structure OverwriteCoordOnePre (w : ℕ) (a : OverwriteCoordOneArgs)
    (s : Memory.State) : Prop where
  root_pre : RootPointOpPre w (a.env.fe, (a.coord.node, a.coord.id)) s
  hit_pre :
    let prog := rootQueryGenProg (a.env.fe, (a.coord.node, a.coord.id))
    let r1 := (Memory.spec 0).clientResult s prog
    let s1 := (Memory.spec 0).clientState s prog
    r1.hitFlag = 1 ∧ r1.quot = a.coord.quot →
      RootOverwritePre w (a.env.fe, ⟨a.coord.node, a.coord.id, a.coord.quot, a.val⟩) s1
  miss_pre :
    let prog := rootQueryGenProg (a.env.fe, (a.coord.node, a.coord.id))
    let r1 := (Memory.spec 0).clientResult s prog
    let s1 := (Memory.spec 0).clientState s prog
    ¬(r1.hitFlag = 1 ∧ r1.quot = a.coord.quot) →
      OverwriteSub2Pre w ⟨a.env.sub, a.coord, a.val⟩ s1

private theorem realizes_overwriteCoordOneGen :
    Realizes .exact overwriteCoordOneGenProg WordEncoding.encode WordEncoding.encode
      OverwriteCoordOnePre (fun _ _ => 0) := by
  realize [realizes_rootQueryGen, realizes_rootOverwriteGen, realizes_overwriteSub2Gen]
  all_goals
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hv, _, _, _⟩ := h.root_pre
    have hw96 : 96 ≤ w := hv.w_ge
    have h1w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega : w ≠ 0)
    first
    | exact h.root_pre
    | exact h.hit_pre ⟨‹_›, ‹_›⟩
    | exact h.miss_pre fun hh => absurd hh.1 ‹_›
    | exact h.miss_pre fun hh => absurd hh.2 ‹_›
    | exact h1w

private theorem overwriteCoordOne_spec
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
    (vNew : Fin (canonicalSchedule h).valBound) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let c1 := st.seeds.levelCoordEquiv 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) x
    let arg : OverwriteCoordOneArgs :=
      ⟨queryCoordOneEnvOf tl, ⟨c1.node.val, c1.id.val, c1.quot.val⟩, vNew.val⟩
    OverwriteCoordOnePre w arg s ∧
    Memory.FramedTriple w s (overwriteCoordOneGenProg arg) (overwriteCoordOneCost P)
      (overwriteModSet h w base)
      (CanonicalCoordPost h w base padCard scheme (st.rawOverwrite scheme x vNew) s ()) := by
  intro P tl c1 arg
  have h1_le : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  obtain ⟨hrq_pre, hrq_ft, hrq_st, hhit_d, hmiss_lvl⟩ :=
    canonical_rootQuery_probe hU hV.le hfr hrep.rootRep hwfp x
  have hv_rf := canonical_rootForestEnvValid h hU hV.le hfr
  obtain ⟨vals, hcore, _⟩ := hrep.rootRep
  have hro_pre : RootOverwritePre w
      (tl.fe, ⟨c1.node.val, c1.id.val, c1.quot.val, vNew.val⟩) s :=
    ⟨U, V, n, R, p_min, q_min, p_max, q_max, layoutTotalBits h, vals, h, hv_rf, hcore,
      hcore.fe_eq ▸ c1.node.isLt, hcore.fe_eq ▸ c1.id.isLt,
      c1.quot.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two _),
      lt_of_lt_of_eq vNew.isLt (canonicalSchedule_valBound h)⟩
  refine ⟨⟨hrq_pre, fun _ => hrq_st.symm ▸ hro_pre, fun hnot => hrq_st.symm ▸
      (overwriteSub2_spec hU hV hfr hwf hrep hwfp x (hmiss_lvl hnot) vNew).1⟩, ?_⟩
  dsimp only [overwriteCoordOneGenProg, arg, overwriteCoordOneCost]
  refine hrq_ft.seq (Set.empty_subset _) ?_
  rw [hrq_st]
  refine nested_hit_branch (fun hhit1 => ?_) fun hnot => ?_
  · have hc1_n : c1.node = st.seeds.nodeAt 1 h1_le x :=
      st.seeds.levelCoordEquiv_node le_rfl h1_le x
    obtain ⟨hmem, hraw⟩ := overwrite_of_hit hwfp le_rfl h1_le (hhit_d hhit1) vNew
    rw [← hc1_n] at hmem hraw
    have hk_in : c1.id ∈ (st.roots c1.node).table.tableMeta.dom :=
      st.nodeDom_one le_rfl h1_le c1.node ▸ hmem
    let rn' : P.RootNode := { (st.roots c1.node) with
      table := (st.roots c1.node).table.overwrite c1.id (c1.quot, vNew) hk_in }
    have hro_ft := frame_clmul_stream hU hfr hrep.clmulRep
      (rootOverwriteGenProg_framedTriple hv_rf hwf hrep.rootRep c1.node c1.id (c1.quot, vNew))
    refine (hro_ft.frame_mono Set.subset_union_right).mono (le_max_left _ _)
      fun _ _ ⟨⟨hwf', hfr', hpot', hroot', hframe⟩, hcl'⟩ => ?_
    rw [dite_eq_left hk_in] at hroot'
    have hrep' := treeMemRep_of_root_write hU hrep hcl' c1.node rn' rfl hroot' hframe
    have hst_eq : st.rawOverwrite scheme x vNew = st.updateRoot c1.node rn' :=
      hraw.trans (st.overwriteAtNode_one_of_mem scheme c1.node c1.id (c1.quot, vNew) hk_in)
    exact ⟨rfl, hfr', hwf', hst_eq.symm ▸ hrep', hpot'⟩
  · exact (overwriteSub2_spec hU hV hfr hwf hrep hwfp x (hmiss_lvl hnot) vNew).2.mono
      (le_max_right _ _) fun _ _ hp => hp

/-! ## Section 7: External Worst-Case `O(1)` In-Place Overwrite (`overwriteRealGenProg`) -/

/-- External deterministic worst-case `O(1)` in-place value overwrite `⟨env, key, val⟩ ↦ ()`
(`0` `rand` calls), acting as a no-op when `key` is absent. -/
def overwriteRealGenProg (a : OverwriteRealArgs) : Memory.Prog Unit := do
  let c1 ← routeKeyToCoordOneGenProg (a.env.routeZeroEnv, (0, a.key))
  overwriteCoordOneGenProg ⟨a.env.coordOne, c1, a.val⟩

private structure OverwriteRealPreBody (w : ℕ) (a : OverwriteRealArgs)
    (s : Memory.State) : Prop where
  route_pre : RouteKeyToCoordOnePre w (a.env.routeZeroEnv, (0, a.key)) s
  coord_pre :
    let prog := routeKeyToCoordOneGenProg (a.env.routeZeroEnv, (0, a.key))
    let c1 := (Memory.spec 0).clientResult s prog
    let s1 := (Memory.spec 0).clientState s prog
    OverwriteCoordOnePre w ⟨a.env.coordOne, c1, a.val⟩ s1

/-- Safety domain for `overwriteRealGenProg`: top-level `0 → 1` routing and post-routing level-`1`
coordinate overwrite preconditions. -/
def OverwriteRealPre (w : ℕ) (a : OverwriteRealArgs) (s : Memory.State) : Prop :=
  OverwriteRealPreBody w a s

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for
`overwriteRealGenProg`. -/
theorem realizes_overwriteRealGen :
    Realizes .exact overwriteRealGenProg WordEncoding.encode WordEncoding.encode
      OverwriteRealPre (fun _ _ => 0) := by
  realize [realizes_routeKeyToCoordOneGen, realizes_overwriteCoordOneGen]
  all_goals
    obtain ⟨hr, hc⟩ := h
    first | exact hr | exact hc

/-- Canonical `OverwriteRealPre` and `Memory.FramedTriple` specification for
`overwriteRealGenProg`: updates `st` in place to
`st.rawOverwrite scheme ((canonicalSchedule h).embedReal u) vNew` in `cost ≤ overwriteRealCost P`,
modifying only the trinomial scratch buffer at `base` and the unified bitstream of
`layoutTotalBits h` bits (leaving the `clmul` table untouched), and preserving `frontier`,
`Memory.WellFormed`, and `rootForestPot`. Requires `Fits w U` (for `routeKeyToCoordOne_spec`) and
`V < 2 ^ w` (for `LeafCtxValid` and `nodeQuerySub_spec`). -/
theorem overwriteReal_spec
    {U V n R p_min q_min p_max q_max w base padCard : ℕ}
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
    (u : Fin (canonicalSchedule h).univ)
    (vNew : Fin (canonicalSchedule h).valBound) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : OverwriteRealArgs := ⟨queryEnvOf tl, u.val, vNew.val⟩
    OverwriteRealPre w arg s ∧
    Memory.FramedTriple w s (overwriteRealGenProg arg) (overwriteRealCost P)
      (Set.Ico base (base + scratchWords P w) ∪
        Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w))
      (CanonicalCoordPost h w base padCard scheme
        (st.rawOverwrite scheme (P.embedReal u) vNew) s ()) := by
  intro P tl arg
  let x := P.embedReal u
  have hu_lt : u.val < U := lt_of_lt_of_eq u.isLt (canonicalSchedule_univ h)
  obtain ⟨hrk_pre, hrk_ft⟩ :=
    routeKeyToCoordOne_spec hfitU hfr hwf hrep x (Or.inl ⟨rfl, hu_lt, rfl⟩)
  obtain ⟨_, _, _, hrk_res, hrk_fr, hrk_wf, hrep1, hrk_pot⟩ :=
    framedTriple_iff_realization.mp hrk_ft
  obtain ⟨hoc_pre, hoc_ft⟩ :=
    overwriteCoordOne_spec hfitU.le hV (hrk_fr ▸ hfr) hrk_wf hrep1 hwfp x vNew
  have hpost1 : CanonicalCoordPost h w base padCard scheme st s _ _ _ :=
    ⟨hrk_res, hrk_fr, hrk_wf, hrep1, hrk_pot⟩
  have hrk_res' : (Memory.spec 0).clientResult s
      (routeKeyToCoordOneGenProg (arg.env.routeZeroEnv, (0, arg.key))) = _ := hrk_res
  refine ⟨⟨hrk_pre, ?_⟩, ?_⟩
  · dsimp only
    rw [hrk_res']
    exact hoc_pre
  · dsimp only [overwriteRealGenProg, arg, overwriteRealCost]
    refine hrk_ft.seq Set.subset_union_left ?_
    rw [hrk_res]
    exact hoc_ft.mono le_rfl fun _ _ hp => hpost1.trans hp

/-! ## Section 8: Non-Vacuity Witness -/

/-- Closed `ValidRegime` witness (reusing `Ops.exists_validRegime_three_le_depth`) unconditionally
certifying `Fits w U`, `V < 2 ^ w`, `3 ≤ (canonicalSchedule h).depth`,
`WordEncoding.width OverwriteRealArgs = 62`, and containment of the scratch-plus-bitstream
modifies-set in `Set.Ico base (base + totalSpaceWords h w)`, plus an instantiation of
`overwriteReal_spec` (and the absent-key identity `rawOverwrite_eq_self_of_notMem`) conditional on
`TreeMemRep` and `WellFormedPadded` (whose initialization is deferred under `#5349`). -/
private example :
    WordEncoding.width OverwriteRealArgs = 62 ∧
    ∃ (U V n R w base : ℕ) (h : ValidRegime U V n R 1 1 1 1),
      3 ≤ (canonicalSchedule h).depth ∧ Fits w U ∧ V < 2 ^ w ∧
      overwriteModSet h w base ⊆ Set.Ico base (base + totalSpaceWords h w) ∧
      ∀ scheme st d storeLvl padCard s,
        base + totalSpaceWords h w ≤ s.frontier → Memory.WellFormed w s →
        TreeMemRep h w base scheme st padCard s.mem →
        st.WellFormedPadded scheme d storeLvl →
        let P := canonicalSchedule h
        let tl := canonicalTreeLayout h w base
        ∀ (u : Fin P.univ) (vNew : Fin P.valBound),
          let arg : OverwriteRealArgs := ⟨queryEnvOf tl, u.val, vNew.val⟩
          (P.embedReal u ∉ P.paddedDom d → st.rawOverwrite scheme (P.embedReal u) vNew = st) ∧
          OverwriteRealPre w arg s ∧
          Memory.FramedTriple w s (overwriteRealGenProg arg) (overwriteRealCost P)
            (overwriteModSet h w base)
            (CanonicalCoordPost h w base padCard scheme
              (st.rawOverwrite scheme (P.embedReal u) vNew) s ()) := by
  obtain ⟨L, hreg, h3⟩ := exists_validRegime_three_le_depth
  have hfitU : Fits (2 * L + 1) (2 ^ (2 * L)) :=
    Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _)
  have hV : 2 < 2 ^ (2 * L + 1) :=
    lt_of_le_of_lt hreg.two_le_n (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
  have hmod : overwriteModSet hreg (2 * L + 1) 0 ⊆
      Set.Ico 0 (0 + totalSpaceWords hreg (2 * L + 1)) := by
    have hst := canonical_streamBase_add_eq (w := 2 * L + 1) (base := 0) hreg
    refine Set.union_subset (Set.Ico_subset_Ico_right ?_)
      (Set.Ico_subset_Ico (Nat.zero_le _) hst.le)
    dsimp only [canonicalTreeLayout, canonicalMinimapEnv] at hst
    omega
  exact ⟨rfl, 2 ^ (2 * L), 2, 2 ^ L, 2 ^ L, 2 * L + 1, 0, hreg, h3, hfitU, hV, hmod,
    fun _ _ _ _ _ _ hfr hwf hrep hwfp u vNew =>
      ⟨fun hout => TreeSchedule.TreeState.rawOverwrite_eq_self_of_notMem hwfp hout vNew,
        overwriteReal_spec hfitU hV hfr hwf hrep hwfp u vNew⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.UpdateOps

end
