/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.NodeEnv
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.StepCoord
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.Tactic.Realize

/-!
# Uniform Non-Root Node Query Program (`Ops.NodeQuery`)

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Sections 5.3 and 5.6). Composes the compact `33`-word non-root node environment (`NodeSubEnv`,
`nodeSubEnvOf`) directly from `Layout.LeafStageEnv`, `LeafSpillParams`, and `Ops.InnerEnvParams`
and implements the uniform `2 ≤ ℓ ≤ depth` single-node storage lookup (`nodeQuerySubGenProg`),
dispatching inner levels (`2 ≤ ℓ < depth`) to `buildNodeInnerEnvGenProg` and `innerQueryGenProg`
and leaf level (`ℓ = depth`) to `Layout.stageLeafHdrGenProg` and `minimapQueryGenProg`:

1. **Composed node-operation records (`NodeSubEnv`, `nodeSubEnvOf`, `waitParamsOfSub`,
   `NodeKeySubArgs`)**: flat `word_enc_structure` records with `WordEncoding` instances (`33` and
   `36` words) plus the `5`-word `WaitEnvParams` projection, reusing `Layout.LeafStageEnv`,
   `LeafSpillParams`, and `Ops.InnerEnvParams` with zero duplicated layout helpers.
2. **Uniform single-node lookup (`nodeQuerySubGenProg`, `NodeQuerySubPre`,
   `realizes_nodeQuerySubGen`)**: parameter-free (`¬ReadsWidth`) `Realizes .exact` (`work = 0`)
   lookup enforcing `2 ≤ a.level ∧ a.level ≤ a.env.ls.depth` and returning `MinimapQueryResult`
   (`found`, `quot`, `val`).
3. **Canonical framed specification (`nodeQuerySub_spec`)**: proves `NodeQuerySubPre` and
   `Memory.FramedTriple` (`cost ≤ 54`, modifies confined to the pre-forest bitstream slice
   `[tl.mm.streamBase, tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w)`) with
   `CanonicalCoordPost` matching `nodeQueryResultOf (st.nodeQuery scheme ℓ _ hℓ u k)` over
   `TreeMemRep` under `U ≤ 2 ^ w` and `V < 2 ^ w`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.NodeSubEnv`, `encNodeSubEnv`,
  `nodeSubEnvOf`, `waitParamsOfSub`: compact `33`-word non-root node environment composed from
  `LeafStageEnv`, `LeafSpillParams`, and `InnerEnvParams`, plus its `5`-word `WaitEnvParams`
  projection.
* `NodeKeySubArgs`, `encNodeKeySubArgs`, `nodeQueryResultOf`: shared `36`-word keyed non-root node
  argument record and canonical `Option (Fin Q × Fin V) → MinimapQueryResult` encoder.
* `nodeQuerySubGenProg`, `NodeQuerySubPre`: uniform non-root (`2 ≤ ℓ ≤ depth`) node lookup program
  and safety domain.

## Main results

* `realizes_nodeQuerySubGen`: uniform parameter-free `Realizes .exact` certificate (`work = 0`)
  for `nodeQuerySubGenProg`.
* `canonical_stageLeaf_ctx`: canonical split-leaf staging bundle (`StageLeafHdrPre`, cost-`10`
  `Memory.FramedTriple`, `CanonicalCoordPost`, and staged `LeafCtxValid`) under `U ≤ 2 ^ w` and
  `V < 2 ^ w`.
* `nodeQuerySub_spec`: canonical `NodeQuerySubPre` and `Memory.FramedTriple` (`cost ≤ 54`,
  `CanonicalCoordPost`) refinement of `nodeQuerySubGenProg` against `TreeState.nodeQuery` over
  `TreeMemRep`.
* `readBitsAt_nodeQuerySub_of_ge_workPath`: `nodeQuerySubGenProg` preserves every bitstream slice
  starting at or above `workPathOffOf (canonicalSchedule h)` under the canonical hypotheses of
  `nodeQuerySub_spec`.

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
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageTable
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSpillover
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage

/-! ## Section 1: Composed Non-Root Node Environment Records -/

/-- Compact `33`-word runtime environment for non-root (`2 ≤ ℓ ≤ depth`) node query, overwrite,
and replace operations, composed directly from `LeafStageEnv`, `LeafSpillParams`, and
`InnerEnvParams`. -/
structure NodeSubEnv where
  /-- Split-leaf header staging and slot-addressing view (`22` words). -/
  ls : LeafStageEnv
  /-- Leaf spillover packing/unpacking parameters (`5` words). -/
  sp : LeafSpillParams
  /-- Inner-node `LevelDesc` and payload view (`6` words). -/
  ip : InnerEnvParams
  deriving DecidableEq

/-- Faithful `33`-word register encoding of `NodeSubEnv`. -/
word_enc_structure encNodeSubEnv : NodeSubEnv where
  ls : encLeafStageEnv, sp : encLeafSpillParams, ip : encInnerEnvParams

instance : WordEncoding NodeSubEnv := ⟨33, encNodeSubEnv⟩

/-- Project the `33`-word `NodeSubEnv` from `tl : TreeLayout`. -/
@[expose] def nodeSubEnvOf (tl : TreeLayout) : NodeSubEnv :=
  ⟨tl.leafStageEnv, tl.sp, innerParamsOf tl⟩

/-- Project the `5`-word `WaitEnvParams` from live `NodeSubEnv` fields. -/
abbrev waitParamsOfSub (ns : NodeSubEnv) : WaitEnvParams :=
  ⟨ns.ls.mm.streamBase, ns.ls.mm.w, ns.ip.descBaseOff, ns.ip.descFieldBits, ns.ls.depth⟩

/-- Shared `36`-word argument record `(env, level, node, key)` for keyed non-root node operations
(`2 ≤ level ≤ depth`). -/
structure NodeKeySubArgs where
  /-- Compact non-root node environment (`33` words). -/
  env : NodeSubEnv
  /-- Target tree level `ℓ` (`2 ≤ ℓ ≤ depth`). -/
  level : ℕ
  /-- Node index `u` at level `ℓ`. -/
  node : ℕ
  /-- Local node key ID `k < 2 ^ idBits ℓ`. -/
  key : ℕ
  deriving DecidableEq

/-- Faithful `36`-word register encoding of `NodeKeySubArgs`. -/
word_enc_structure encNodeKeySubArgs : NodeKeySubArgs where
  env : encNodeSubEnv, level : wordWords, node : wordWords, key : wordWords

instance : WordEncoding NodeKeySubArgs := ⟨36, encNodeKeySubArgs⟩

/-- Encode an optional `(quot, val)` node-query hit into a `3`-word `MinimapQueryResult`. -/
@[expose] def nodeQueryResultOf {Q V : ℕ} : Option (Fin Q × Fin V) → MinimapQueryResult
  | none => ⟨0, 0, 0⟩
  | some (q, v) => ⟨1, q.val, v.val⟩

/-! ## Section 2: Uniform Non-Root Node Query Program (`nodeQuerySubGenProg`) -/

private def unpackQueryResult : ℕ × (ℕ × ℕ) → Memory.Prog MinimapQueryResult
  | (found, (q, v)) => pure ⟨found, q, v⟩

private theorem realizes_unpackQueryResult :
    Realizes .exact unpackQueryResult WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private theorem unpackQueryResult_framedTriple {w Q V : ℕ} {s : Memory.State} {S : Set ℕ}
    {o : Option (Fin Q × Fin V)} {out : ℕ × (ℕ × ℕ)} {P : MinimapQueryResult → Memory.State → Prop}
    (hout : match o with | none => out = (0, (0, 0)) | some (q, v) => out = (1, (q.val, v.val)))
    (hP : P (nodeQueryResultOf o) s) :
    Memory.FramedTriple w s (unpackQueryResult out) 0 S P := by
  rcases o with _ | ⟨q, v⟩ <;> exact hout ▸ Memory.FramedTriple.pure hP

private theorem match_eq_nodeQueryResultOf {Q V : ℕ} {o : Option (Fin Q × Fin V)}
    {out : MinimapQueryResult}
    (h : match o with | none => out = ⟨0, 0, 0⟩ | some (q, v) => out = ⟨1, q.val, v.val⟩) :
    out = nodeQueryResultOf o := by
  rcases o with _ | ⟨q, v⟩ <;> exact h

/-- Uniform non-root (`2 ≤ ℓ ≤ depth`) single-node storage lookup
`⟨env, ℓ, u, k⟩ ↦ ⟨found, quot, val⟩` (`36`-word input, `cost ≤ 54`). -/
def nodeQuerySubGenProg (a : NodeKeySubArgs) : Memory.Prog MinimapQueryResult :=
  if a.level < a.env.ls.depth then do
    let ie ← buildNodeInnerEnvGenProg ((a.env.ip, a.level), a.node)
    let res ← innerQueryGenProg (ie, a.key)
    unpackQueryResult res
  else do
    stageLeafHdrGenProg (a.env.ls, a.node)
    let slotsOff := a.env.ls.leafSlotsBaseOff + a.node * (a.env.ls.mm.nLeaf * a.env.sp.memBits)
    minimapQueryGenProg (⟨a.env.ls.mm, a.env.sp, ⟨a.env.ls.workTmpHdrOff, slotsOff⟩⟩, a.key)

/-- Safety domain for `nodeQuerySubGenProg`, enforcing `2 ≤ a.level ∧ a.level ≤ a.env.ls.depth`. -/
@[expose] def NodeQuerySubPre (w : ℕ) (a : NodeKeySubArgs) (s : Memory.State) : Prop :=
  2 ≤ a.level ∧ a.level ≤ a.env.ls.depth ∧
  (a.level < a.env.ls.depth →
    BuildNodeInnerEnvPre w ((a.env.ip, a.level), a.node) s ∧
    InnerQueryPre w
      ((Memory.spec 0).clientResult s
        (buildNodeInnerEnvGenProg ((a.env.ip, a.level), a.node)), a.key) s) ∧
  (¬ a.level < a.env.ls.depth →
    StageLeafHdrPre w (a.env.ls, a.node) s ∧
    Fits w (a.env.ls.mm.nLeaf * a.env.sp.memBits) ∧
    Fits w (leafSlotsBitOff a.env.ls a.env.sp.memBits a.node) ∧
    MinimapQueryPre w
      (⟨a.env.ls.mm, a.env.sp,
        ⟨a.env.ls.workTmpHdrOff, leafSlotsBitOff a.env.ls a.env.sp.memBits a.node⟩⟩, a.key)
      ((Memory.spec 0).clientState s (stageLeafHdrGenProg (a.env.ls, a.node))))

/-- Uniform parameter-free `Realizes .exact` certificate for `nodeQuerySubGenProg`. -/
theorem realizes_nodeQuerySubGen :
    Realizes .exact nodeQuerySubGenProg WordEncoding.encode WordEncoding.encode
      NodeQuerySubPre (fun _ _ => 0) := by
  realize [realizes_buildNodeInnerEnvGen, realizes_innerQueryGen, realizes_unpackQueryResult,
    realizes_stageLeafHdrGen, realizes_minimapQueryGen]
  all_goals
    obtain ⟨_, _, hr_in, hr_lf⟩ := h
    first
    | (obtain ⟨hbi, hiq⟩ := hr_in ‹_›
       try rw [(buildNodeInnerEnv_state_and_cost d.env.ip d.level d.node s).1]
       first | exact hbi | exact hiq)
    | (obtain ⟨hst, hfit_sl, hfit_off, hmq⟩ := hr_lf ‹_›
       dsimp only [leafSlotsBitOff] at hfit_off hmq
       first | exact hst | exact hfit_sl | exact hfit_off | exact hmq)

/-! ## Section 3: Canonical `TreeMemRep` Specification (`nodeQuerySub_spec`) -/

private theorem nodeQuerySub_inner_spec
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
    (k : Fin (2 ^ (canonicalSchedule h).idBits ℓ)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : NodeKeySubArgs := ⟨nodeSubEnvOf tl, ℓ, u.val, k.val⟩
    NodeQuerySubPre w arg s ∧
    Memory.FramedTriple w s (nodeQuerySubGenProg arg) 54
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      (fun r t =>
        CanonicalCoordPost h w base padCard scheme st s
          (nodeQueryResultOf (st.nodeQuery scheme ℓ (Nat.one_le_of_lt h2) hlt.le u k)) r t ∧
        ∀ off width, workPathOffOf P ≤ off →
          readBitsAt tl.mm.streamBase off width w t.mem =
            readBitsAt tl.mm.streamBase off width w s.mem) := by
  intro P tl arg
  have hrdy := canonical_seedEvalReady h hU hV.le hfr hrep.clmulRep
  obtain ⟨hbi_pre, hbi_st, hbi_vh, hbi_mc, hbi_res, hmbd, hpbd⟩ :=
    buildNodeInnerEnv_canonical_spec hU hV.le hfr hrep h2 hlt u
  obtain ⟨hwth_fbo, hfbo_tb⟩ := canonical_workTmpHdr_bounds h
  set ie := nodeInnerTableEnv h w tl.mm.streamBase ℓ u.val
  have hir := hrep.innerRep ℓ h2 hlt u
  have hmbd_tb : ie.metaBitOff < layoutTotalBits h := by omega
  have hiq_pre : InnerQueryPre w (ie, k.val) s :=
    ⟨layoutTotalBits h, (st.inner ℓ h2 hlt u).table.tableMeta, rfl, k.isLt, hir.metaRep,
      hir.quotBits_le_w, hir.valBits_le_w, hmbd_tb, hpbd, hrdy.hfit_tb, hrdy.hfr_st⟩
  have hbi_ft : Memory.FramedTriple w s (buildNodeInnerEnvGenProg ((innerParamsOf tl, ℓ), u.val))
      48 ∅ fun ie' t => ie' = ie ∧ t = s :=
    framedTriple_iff_realization.mpr
      ⟨hbi_vh, hbi_mc.le, hbi_st.symm ▸ Memory.Modifies.refl ∅ s, ⟨hbi_res, hbi_st⟩⟩
  refine ⟨⟨h2, hlt.le, fun _ => ⟨hbi_pre, hbi_res.symm ▸ hiq_pre⟩,
    fun hge => absurd hlt hge⟩, ?_⟩
  dsimp only [nodeQuerySubGenProg, arg]
  rw [ite_eq_left (show ℓ < (nodeSubEnvOf tl).ls.depth from hlt)]
  refine hbi_ft.call_eq (c₂ := 6) (Set.empty_subset _) ?_
  refine (innerQuery_framedTriple rfl hir hmbd_tb hpbd hrdy.hfr_st k).call (c₂ := 0)
    (Set.empty_subset _) fun out t ⟨ht, hout⟩ _ => ?_
  subst ht
  rw [TreeSchedule.TreeState.nodeQuery_inner scheme st (Nat.one_le_of_lt h2) h2 hlt hlt.le u k]
  exact unpackQueryResult_framedTriple hout ⟨⟨rfl, rfl, hwf, hrep, rfl⟩, fun _ _ _ => rfl⟩

/-- Canonical split-leaf staging bundle for leaf `u`: establishes `StageLeafHdrPre`, the cost-`10`
`Memory.FramedTriple` pinning the staged post-state `s₁`, `CanonicalCoordPost` preserving
`TreeMemRep` and `rootForestPot`, and `LeafCtxValid` at
`⟨tl.wl.workTmpHdrOff, leafSlotsBitOff tl.leafStageEnv tl.sp.memBits u.val⟩` in `s₁`. -/
theorem canonical_stageLeaf_ctx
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
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let s₁ := (Memory.spec 0).clientState s (stageLeafHdrGenProg (tl.leafStageEnv, u.val))
    let slotsOff := leafSlotsBitOff tl.leafStageEnv tl.sp.memBits u.val
    StageLeafHdrPre w (tl.leafStageEnv, u.val) s ∧
    Memory.FramedTriple w s (stageLeafHdrGenProg (tl.leafStageEnv, u.val)) 10
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      (fun _ t => t = s₁) ∧
    CanonicalCoordPost h w base padCard scheme st s () () s₁ ∧
    LeafCtxValid w (layoutTotalBits h) (P.quotUniv P.depth) P.valBound
      ⟨tl.mm, tl.sp, ⟨tl.wl.workTmpHdrOff, slotsOff⟩⟩
      scheme (st.leaves u).toFixedEncoded s₁ := by
  intro P tl s₁ slotsOff
  have hrdy := canonical_seedEvalReady h hU hV.le hfr hrep.clmulRep
  have hrdy_f := canonical_seedEvalReady_forest h hU hfr hrep.clmulRep
  have r := canonical_region_order h
  obtain ⟨hwth_fbo, hfbo_tb⟩ := canonical_workTmpHdr_bounds h
  have htab_wth : mmLookupEndOff tl.mm ≤ workTmpHdrOffOf P :=
    r.lkp_alt.trans (r.alt_w.trans (r.w_m.trans (r.m_s3.trans
      (r.s3_l2.trans (r.l2_lsh.trans r.lsh_lt_wth.le)))))
  obtain ⟨hsl_pre, _, _, hsl_fr, hsl_wf, hrep₁, hleaf₁, hsl_pot, _⟩ :=
    stageLeaf_canonical_spec hU hfr hwf hrep u
  have ⟨tb, _, _, _, hhb_w, _, hsub_bd, hsp_bd, htab_bd, _, _, _, hfr_tb⟩ := hsl_pre
  have hst_ft : Memory.FramedTriple w s (stageLeafHdrGenProg (tl.leafStageEnv, u.val)) 10
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      fun _ t => t = s₁ :=
    (stageLeafHdrGenProg_framedTriple (totalBitsR := tb) (totalBitsW := forestBitOffOf P)
      (ls := tl.leafStageEnv) (u := u.val) rfl hwf hhb_w
      (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hsub_bd)
      (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hsp_bd)
      ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _).trans_lt htab_bd)
      (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hwth_fbo) hfr_tb hrdy_f.hfr_st).mono le_rfl
      fun _ _ ht => ht.trans (clientState_stageLeafHdrGenProg tl.leafStageEnv u.val s).symm
  have h11 : 11 ≤ w := by
    have := h.mul_param_le_log (c := 3) (by decide)
    have := (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
      ((Nat.pow_log_le_self 2 (Nat.zero_lt_of_lt h.two_le_n).ne').trans
        ((Nat.le_mul_of_pos_left n Nat.two_pos).trans (h.two_mul_n_le_univ.trans hU)))
    omega
  have hsl_bd : slotsOff + tl.mm.nLeaf * tl.sp.memBits ≤ layoutTotalBits h := by
    have hm := (Nat.succ_mul u.val _).symm ▸
      Nat.mul_le_mul_right (tl.mm.nLeaf * tl.sp.memBits) u.isLt
    dsimp only [slotsOff, leafSlotsBitOff, TreeLayout.leafStageEnv, tl, canonicalTreeLayout,
      canonicalMinimapEnv, layoutTotalBits, P] at hm ⊢
    omega
  exact ⟨hsl_pre, hst_ft, ⟨rfl, hsl_fr, hsl_wf, hrep₁, hsl_pot⟩,
    ⟨rfl, rfl, h11, rfl, (canonicalSchedule_valBound h).symm ▸ hV, rfl,
      (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide))
        (two_mul_quotUniv_lt_univ h (Nat.one_le_of_lt P.two_le_depth) le_rfl)).le.trans hU,
      (hwth_fbo.trans hfbo_tb).le, hsl_bd,
      (htab_wth.trans (Nat.le_add_right _ _)).trans (hwth_fbo.trans hfbo_tb).le,
      hsl_fr ▸ hrdy.hfr_st, hrep₁.mmTabRep, hleaf₁⟩⟩

private theorem nodeQuerySub_leaf_spec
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
    (k : Fin (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : NodeKeySubArgs := ⟨nodeSubEnvOf tl, P.depth, u.val, k.val⟩
    NodeQuerySubPre w arg s ∧
    Memory.FramedTriple w s (nodeQuerySubGenProg arg) 54
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      (fun r t =>
        CanonicalCoordPost h w base padCard scheme st s
          (nodeQueryResultOf (st.nodeQuery scheme P.depth
            (Nat.one_le_of_lt P.two_le_depth) le_rfl u k)) r t ∧
        ∀ off width, workPathOffOf P ≤ off →
          readBitsAt tl.mm.streamBase off width w t.mem =
            readBitsAt tl.mm.streamBase off width w s.mem) := by
  intro P tl arg
  have hrdy := canonical_seedEvalReady h hU hV.le hfr hrep.clmulRep
  obtain ⟨hsl_pre, hst_ft, hpost₁, hc⟩ := canonical_stageLeaf_ctx hU hV hfr hwf hrep u
  refine ⟨⟨P.two_le_depth, le_rfl, fun hlt => absurd hlt (lt_irrefl _), fun _ => ⟨hsl_pre,
    hrdy.hfit_tb.of_le ((Nat.le_add_left _ _).trans hc.slots_bd),
    hrdy.hfit_tb.of_le ((Nat.le_add_right _ _).trans hc.slots_bd),
    ⟨layoutTotalBits h, P.quotUniv P.depth, scheme, (st.leaves u).toFixedEncoded,
      hc, rfl, rfl, k.isLt, hrdy.hfit_tb⟩⟩⟩, ?_⟩
  dsimp only [nodeQuerySubGenProg, arg]
  rw [ite_eq_right (show ¬ P.depth < (nodeSubEnvOf tl).ls.depth from lt_irrefl _)]
  refine (hst_ft.call (c₂ := 12) subset_rfl fun _ t ht _ => ht ▸
    ((minimapQuery_framedTriple hc rfl rfl k).frame_mono (Set.empty_subset _)).mono le_rfl
      fun out t' ⟨ht', hout⟩ => by
        subst ht'
        refine ⟨(TreeSchedule.TreeState.nodeQuery_depth scheme st
          (Nat.one_le_of_lt P.two_le_depth) le_rfl u k).symm ▸
            ⟨match_eq_nodeQueryResultOf hout, hpost₁.frontier_eq, hpost₁.wf,
              hpost₁.rep, hpost₁.pot_eq⟩, fun _ _ hlo => ?_⟩
        rw [clientState_stageLeafHdrGenProg]
        exact readBitsAt_writeBitsAt_of_disjoint (Nat.zero_lt_of_lt hrdy.h2bTri_lt)
          (Or.inl hlo) s.mem _).mono
    (by decide) fun _ _ hp => hp

/-- Canonical `NodeQuerySubPre` and `Memory.FramedTriple` specification for `nodeQuerySubGenProg`
at every non-root level `2 ≤ ℓ ≤ depth` (`cost ≤ 54`, modifies confined to the pre-forest bitstream
slice `[tl.mm.streamBase, tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w)`), preserving
`TreeMemRep` and `rootForestPot` and matching `TreeState.nodeQuery` under `U ≤ 2 ^ w` and
`V < 2 ^ w`. -/
theorem nodeQuerySub_spec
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
    (k : Fin (2 ^ (canonicalSchedule h).idBits ℓ)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : NodeKeySubArgs := ⟨nodeSubEnvOf tl, ℓ, u.val, k.val⟩
    NodeQuerySubPre w arg s ∧
    Memory.FramedTriple w s (nodeQuerySubGenProg arg) 54
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      (CanonicalCoordPost h w base padCard scheme st s
        (nodeQueryResultOf (st.nodeQuery scheme ℓ (Nat.one_le_of_lt h2) hℓ u k))) := by
  by_cases hlt : ℓ < (canonicalSchedule h).depth
  · obtain ⟨hp, hft⟩ := nodeQuerySub_inner_spec hU hV hfr hwf hrep h2 hlt u k
    exact ⟨hp, hft.mono le_rfl fun _ _ hq => hq.1⟩
  · obtain rfl : ℓ = (canonicalSchedule h).depth := by omega
    obtain ⟨hp, hft⟩ := nodeQuerySub_leaf_spec hU hV hfr hwf hrep u k
    exact ⟨hp, hft.mono le_rfl fun _ _ hq => hq.1⟩

/-- Under the canonical hypotheses of `nodeQuerySub_spec`, `nodeQuerySubGenProg` preserves every
bitstream slice starting at or above `workPathOffOf (canonicalSchedule h)`: inner levels are
read-only, and the leaf level stages only `[workTmpHdrOffOf P, workPathOffOf P)`. -/
theorem readBitsAt_nodeQuerySub_of_ge_workPath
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
    {off width : ℕ} (hlo : workPathOffOf (canonicalSchedule h) ≤ off) :
    let tl := canonicalTreeLayout h w base
    readBitsAt tl.mm.streamBase off width w
      ((Memory.spec 0).clientState s
        (nodeQuerySubGenProg ⟨nodeSubEnvOf tl, ℓ, u.val, k.val⟩)).mem =
    readBitsAt tl.mm.streamBase off width w s.mem := by
  by_cases hlt : ℓ < (canonicalSchedule h).depth
  · obtain ⟨_, _, _, _, hwp⟩ :=
      framedTriple_iff_realization.mp (nodeQuerySub_inner_spec hU hV hfr hwf hrep h2 hlt u k).2
    exact hwp off width hlo
  · obtain rfl : ℓ = (canonicalSchedule h).depth := by omega
    obtain ⟨_, _, _, _, hwp⟩ :=
      framedTriple_iff_realization.mp (nodeQuerySub_leaf_spec hU hV hfr hwf hrep u k).2
    exact hwp off width hlo

/-! ## Section 4: Closed Non-Vacuity Witnesses -/

/-- Unconditional concrete inner-branch (`depth = 3`, `ℓ = 2`, `2 ≤ ℓ < depth`) witness executing
`nodeQuerySubGenProg` on an all-zero `LevelDesc` + empty inner table (`NodeQuerySubPre` and
`Memory.FramedTriple` returning `⟨0, 0, 0⟩` with `t = s₀`). -/
private example :
    let s₀ : Memory.State := ⟨fun _ => 0, 100⟩
    let ls₀ : LeafStageEnv :=
      ⟨⟨16, 0, 1, 1, 1, 1, 1, 0, 0⟩, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    let sp₀ : LeafSpillParams := ⟨16, 1, 0, 0, 0⟩
    let ip₀ : InnerEnvParams := ⟨0, 16, 0, 4, 0, 0⟩
    let arg₀ : NodeKeySubArgs := ⟨⟨ls₀, sp₀, ip₀⟩, 2, 0, 0⟩
    NodeQuerySubPre 16 arg₀ s₀ ∧
    Memory.FramedTriple 16 s₀ (nodeQuerySubGenProg arg₀) 54 ∅
      (fun out t => out = ⟨0, 0, 0⟩ ∧ t = s₀) := by
  intro s₀ ls₀ sp₀ ip₀ arg₀
  have hloc : LevelDescAccessPre 16 ⟨0, 0, 4, 16, 2⟩ s₀ :=
    ⟨300, rfl, by decide, by decide, by decide, by decide, by decide⟩
  have hdesc0 : readLevelDescPure ⟨0, 0, 4, 16, 2⟩ s₀.mem =
      ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
    have h0 (off : ℕ) : readBitsAt 0 off 4 16 (fun _ => 0) = 0 := readBitSlice_zero rfl rfl
    simp only [readLevelDescPure, s₀, h0]
  obtain ⟨_, _, hbi_res⟩ := buildNodeInnerEnv_state_and_cost ip₀ 2 0 s₀
  obtain ⟨_, _, hld_res⟩ := readLevelDesc_state_and_cost ⟨0, 0, 4, 16, 2⟩ s₀
  have hie_eq : (Memory.spec 0).clientResult s₀ (buildNodeInnerEnvGenProg ((ip₀, 2), 0)) =
      ⟨16, 0, 0, 0, 0, 0, 0, 0⟩ := by
    rw [hbi_res]
    dsimp only [ip₀]
    rw [hld_res, hdesc0]
    rfl
  have hmeta : InnerTableMetaRep ⟨16, 0, 0, 0, 0, 0, 0, 0⟩
      (StorageTable.empty 0 0 le_rfl le_rfl).tableMeta s₀.mem :=
    ⟨by decide, by decide, by decide, fun i => i.elim0⟩
  have htbl : InnerTableRep ⟨16, 0, 0, 0, 0, 0, 0, 0⟩ 1 1
      (StorageTable.empty 0 0 le_rfl le_rfl) s₀.mem :=
    ⟨hmeta, by decide, by decide, by decide, by decide, Or.inl le_rfl,
      fun i => i.elim0, fun i => i.elim0⟩
  have hpre₀ : NodeQuerySubPre 16 arg₀ s₀ := by
    refine ⟨by decide, by decide, fun _ => ⟨⟨hloc, ?_⟩, ?_⟩,
      fun hge => absurd (by decide : 2 < 3) hge⟩
    · dsimp only [arg₀, ip₀]
      rw [hld_res, hdesc0]
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    · rw [hie_eq]
      exact ⟨300, (StorageTable.empty 0 0 le_rfl le_rfl).tableMeta, rfl, by decide, hmeta,
        by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hft₀ : Memory.FramedTriple 16 s₀ (nodeQuerySubGenProg arg₀) 54 ∅
      (fun out t => out = ⟨0, 0, 0⟩ ∧ t = s₀) := by
    dsimp only [nodeQuerySubGenProg, arg₀]
    rw [ite_eq_left (by decide : 2 < ls₀.depth)]
    have hbi_ft := buildNodeInnerEnvGenProg_framedTriple (ip := ip₀) (ℓ := 2) (u := 0)
      (totalBits := 300) (s := s₀) rfl (by decide) (by decide) (by decide) (by decide)
    dsimp only [ip₀] at hbi_ft
    rw [hdesc0] at hbi_ft
    refine hbi_ft.call_eq (c₂ := 6) subset_rfl ?_
    exact (innerQuery_framedTriple (totalBits := 300) rfl htbl (by decide) (by decide)
      (by decide) ⟨0, by decide⟩).call (c₂ := 0) subset_rfl fun _ _ ⟨ht, hout⟩ _ =>
      ht ▸ unpackQueryResult_framedTriple (o := (none : Option (Fin 1 × Fin 1)))
        (StorageTable.query_empty .. ▸ hout) ⟨rfl, rfl⟩
  exact ⟨hpre₀, hft₀⟩

/-- Unconditional concrete leaf-branch (`depth = 3`, `ℓ = 3`, `ℓ = depth`) witness exercising both
`stageLeafHdrGenProg` (staging nonzero header `1` from `leafSpillHdrBaseOff = 8` into
`workTmpHdrOff = 10`, mutating word `0` from `281` to `1305`) and `minimapQueryGenProg` (returning
hit `⟨1, 0, 2⟩`). -/
private example :
    let mm : MinimapEnv := ⟨16, 0, 1, 1, 2, 2, 1, 0, 4⟩
    let ls : LeafStageEnv := ⟨mm, 3, 1, 0, 6, 1, 0, 0, 0, 0, 8, 2, 10, 12⟩
    let sp : LeafSpillParams := ⟨16, 3, barrettMuLo 16 3, barrettMuHi 16 3, 1⟩
    let ip : InnerEnvParams := ⟨0, 16, 0, 0, 0, 0⟩
    let arg₁ : NodeKeySubArgs := ⟨⟨ls, sp, ip⟩, 3, 0, 0⟩
    let s₀ : Memory.State := ⟨fun a => if a = 0 then 281 else 0, 4⟩
    readBitsAt 0 10 2 16 s₀.mem = 0 ∧
    NodeQuerySubPre 16 arg₁ s₀ ∧
    Memory.FramedTriple 16 s₀ (nodeQuerySubGenProg arg₁) 54 (Set.Ico 0 (packedWords 16 1 16))
      (fun out t => out = ⟨1, 0, 2⟩ ∧ t.frontier = 4 ∧
        readBitsAt 0 10 2 16 t.mem = 1 ∧ t.mem 0 = 1305) := by
  intro mm ls sp ip arg₁ s₀
  let scheme : DynamicMatching.Scheme 1 1 := fun _ => Equiv.refl (Fin 2)
  let enc : Minimap.FixedEncoded 1 1 (1 * 3) := ⟨⟨1, by decide⟩, fun _ => ⟨0, by decide⟩⟩
  have h0 (x : Fin 1) : x.val = 0 := Nat.lt_one_iff.mp x.isLt
  have htab : MinimapTablesRep mm (1 * 3) scheme s₀.mem :=
    ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
      fun r hr => by rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl <;> decide,
      fun subIdx u => by
        set S := (Cslib.BitString.subsetEquiv 1 1).symm subIdx
        have hu : u ∈ S.val := Finset.eq_univ_of_card S.val S.property ▸ Finset.mem_univ u
        simp only [dite_eq_left hu, h0 subIdx, h0]
        decide⟩
  have hdec (kU : Fin (Spillover.spillUniv (1 * 3) 1)) (bU : Fin 1) :
      Spillover.decodeVal (kU, enc.slots bU) = kU.val * 2 := by
    simp only [Spillover.decodeVal, enc, show Spillover.memBits (1 * 3) 1 = 1 by decide,
      pow_one, add_zero]
  have hlt (kU : Fin (Spillover.spillUniv (1 * 3) 1)) (bU : Fin 1) :
      Spillover.decodeVal (kU, enc.slots bU) < 1 * 3 := (hdec kU bU).symm ▸ by
    have : kU.val < 2 := (show Spillover.spillUniv (1 * 3) 1 = 2 by decide) ▸ kU.isLt
    omega
  have hst_ft := stageLeafHdrGenProg_splitToMinimap_framedTriple (w := 16) (totalBits := 16)
    (memBits := 1) (ls := ls) (u := 0) (enc := enc) rfl
    ⟨by decide, fun a => by by_cases ha : a = 0 <;> simp only [s₀, ha, ↓reduceIte] <;> decide⟩ htab
    ⟨(Minimap.wellFormed_iff_queryFin_isSome le_rfl scheme enc).mpr fun u hu => by
      simp only [Minimap.queryFin, Minimap.lookupHeader_of_mem le_rfl scheme enc.header
        (Minimap.activeSet_eq_headerEquiv_symm enc ▸ hu), Spillover.decode?, hlt,
        ↓reduceDIte, Option.isSome_some],
      by decide, by decide, fun b => (Fin.eq_zero b).symm ▸
        (by decide : readLeafSlotVal 0 (12 + (0 : Fin 1).val * 1) 1 16 s₀.mem = (enc.slots 0).val)⟩
    (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide)) (by decide)
  obtain ⟨_, _, _, hfr₁, hleaf₁, hdisj₁⟩ := framedTriple_iff_realization.mp hst_ft
  have hc₁ : LeafCtxValid 16 16 1 3 ⟨mm, sp, ⟨10, 12⟩⟩ scheme enc
      ((Memory.spec 0).clientState s₀ (stageLeafHdrGenProg (ls, 0))) :=
    ⟨rfl, rfl, by decide, rfl, by decide, by decide, by decide, by decide, by decide, by decide,
      hfr₁.symm ▸ (by decide : 0 + packedWords 16 1 16 ≤ 4),
      htab.congr fun o wd _ hhi => hdisj₁ o wd (Or.inl (hhi.trans (by decide))), hleaf₁⟩
  have hq0 : (Minimap.queryFin scheme enc (0 : Fin 1)).map finProdFinEquiv.symm =
      some (⟨0, by decide⟩, ⟨2, by decide⟩) := by
    let dec := (Minimap.headerEquiv 1 1 (Spillover.spillUniv (1 * 3) 1)).symm enc.header
    have hm0 := (Finset.eq_univ_of_card _ dec.1.property).symm ▸ Finset.mem_univ (0 : Fin 1)
    have hv := Minimap.val_eq_headerEquiv_symm enc.header
    dsimp only at hv
    rw [finFunctionFinEquiv_apply, Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one,
      h0 (Cslib.BitString.subsetEquiv 1 1 dec.1), mul_zero, add_zero] at hv
    rw [Minimap.queryFin, Minimap.lookupHeader_of_mem le_rfl scheme enc.header hm0]
    simp only [Spillover.decode?, hlt, ↓reduceDIte, Option.map_some, Option.some.injEq,
      finProdFinEquiv.symm_apply_eq, Fin.ext_iff, finProdFinEquiv_apply_val]
    rw [hdec, Fin.eq_zero ((dec.1.val.orderIsoOfFin dec.1.property).symm ⟨0, hm0⟩), ← hv]
    rfl
  refine ⟨by decide, ⟨by decide, by decide, fun h => absurd h (lt_irrefl _), fun _ => ⟨⟨16, rfl,
    by decide, by decide, by decide, ⟨by decide, fun h => absurd h (by decide), fun _ =>
      ⟨by decide, by decide, by decide, by decide⟩⟩, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩, by decide, by decide,
    ⟨16, 1, scheme, enc, hc₁, rfl, rfl, by decide, by decide⟩⟩⟩, ?_⟩
  rw [nodeQuerySubGenProg, ite_eq_right (by decide : ¬ arg₁.level < arg₁.env.ls.depth)]
  refine ((framedTriple_with_realization hst_ft).call (c₂ := 12) subset_rfl
    fun _ t ⟨_, ht, _⟩ _ => ht ▸ ((minimapQuery_framedTriple hc₁ rfl rfl (0 : Fin 1)).frame_mono
      (Set.empty_subset _)).mono le_rfl fun out t' ⟨ht', hout⟩ => by
      rw [ht', clientState_stageLeafHdrGenProg]
      exact ⟨by rwa [hq0] at hout, rfl, by decide, by decide⟩).mono (by decide) fun _ _ hp => hp

/-- Canonical `ValidRegime` instantiation witness certifying concrete `U ≤ 2 ^ w`, `V < 2 ^ w`,
and `2 ≤ (canonicalSchedule h).depth`, and applying `nodeQuerySub_spec` conditionally on
`TreeMemRep`. -/
private example :
    ∃ (U V n R w base : ℕ) (h : ValidRegime U V n R 1 1 1 1),
      U ≤ 2 ^ w ∧ V < 2 ^ w ∧ 2 ≤ (canonicalSchedule h).depth ∧
      ∀ scheme st padCard s,
        base + totalSpaceWords h w ≤ s.frontier → Memory.WellFormed w s →
        TreeMemRep h w base scheme st padCard s.mem →
        let P := canonicalSchedule h
        let tl := canonicalTreeLayout h w base
        ∀ (ℓ : ℕ) (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ))
          (k : Fin (2 ^ P.idBits ℓ)),
          let arg : NodeKeySubArgs := ⟨nodeSubEnvOf tl, ℓ, u.val, k.val⟩
          NodeQuerySubPre w arg s ∧
          Memory.FramedTriple w s (nodeQuerySubGenProg arg) 54
            (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
            (CanonicalCoordPost h w base padCard scheme st s
              (nodeQueryResultOf (st.nodeQuery scheme ℓ (Nat.one_le_of_lt h2) hℓ u k))) := by
  let L := thresholdLogN 1 1
  have hL4 : 4 ≤ L := ValidRegime.four_le_thresholdLogN 1 1
  have hU_eq : (2 ^ L) ^ (1 + 1) = (2 ^ (2 * L)) ^ 1 := by
    rw [← Nat.pow_mul, Nat.mul_comm L, pow_one]
  have hreg : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1 :=
    ⟨le_rfl, le_rfl, le_rfl, by decide, le_rfl, hU_eq.le, hU_eq.symm.le, Nat.two_pow_pos L,
      le_rfl, by
        rw [Nat.log_pow Nat.one_lt_two L]
        exact Nat.le_mul_of_pos_right _ (by omega)⟩
  have hU_le : 2 ^ (2 * L) ≤ 2 ^ (2 * L + 1) := Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ _)
  have hV_lt : 2 < 2 ^ (2 * L + 1) :=
    (pow_one 2).symm ▸ Nat.pow_lt_pow_right Nat.one_lt_two (by omega : 1 < 2 * L + 1)
  exact ⟨2 ^ (2 * L), 2, 2 ^ L, 2 ^ L, 2 * L + 1, 0, hreg, hU_le, hV_lt,
    (canonicalSchedule hreg).two_le_depth, fun _ _ _ _ hfr hwf hrep _ h2 hℓ u k =>
      nodeQuerySub_spec hU_le hV_lt hfr hwf hrep h2 hℓ u k⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops

end
