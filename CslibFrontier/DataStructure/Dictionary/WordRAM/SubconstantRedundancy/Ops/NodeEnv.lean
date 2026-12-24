/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Query
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg

/-!
# Runtime Node Environment Builders and Canonical Leaf-Header Staging

Word-RAM environment builders and canonical split-leaf staging specialization (`#5349`,
[LiLiangYuZhou2024], `arXiv:2310.20536v1`, Sections 5.3 and 5.6) over `Layout`, `Ops.Frame`,
`Ops.Ready`, and `DfsLevelDesc`:
1. `buildNodeInnerEnvGenProg` (`cost ≤ 48`, `∅`): inner-node `InnerTableEnv` (`2 ≤ ℓ < depth`).
2. `buildNodeWaitEnvGenProg` (`cost ≤ 144`, `∅`): waiting-list `WaitListEnv` (`2 ≤ ℓ ≤ depth`).
3. `stageLeaf_canonical_spec`: canonical `TreeMemRep` and `rootForestPot` preservation for
   `Layout.stageLeafHdrGenProg` (`cost ≤ 10`), reusing
   `stageLeafHdrGenProg_splitToMinimap_framedTriple`.

## Main definitions
* `InnerEnvParams`, `encInnerEnvParams`, `innerParamsOf`, `innerEnvOfDesc`,
  `buildNodeInnerEnvGenProg`, `BuildNodeInnerEnvPre`
* `WaitEnvParams`, `encWaitEnvParams`, `waitParamsOf`, `waitEnvOfDesc`,
  `buildNodeWaitEnvGenProg`, `BuildNodeWaitEnvPre`

## Main results
* `canonical_workTmpHdr_bounds`, `realizes_buildNodeInnerEnvGen`,
  `buildNodeInnerEnvGenProg_framedTriple`, `buildNodeInnerEnv_canonical_spec`,
  `realizes_buildNodeWaitEnvGen`, `buildNodeWaitEnvGenProg_framedTriple`,
  `buildNodeWaitEnv_raw_spec`, `buildNodeWaitEnv_canonical_spec`, `canonical_leaf_stage_bounds`,
  `stageLeaf_canonical_spec`, `exists_validRegime_four_le_depth`,
  `exists_validRegime_three_le_depth`

## Implementation notes
Helper `_state_and_cost` lemmas support downstream callers of `buildNodeInnerEnvGenProg` and
`buildNodeWaitEnvGenProg`; split-leaf staging reuses `Layout.stageLeafHdrGenProg` directly.

## References
* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsProbe
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageTable
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageWait
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSpillover
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.StepCoordProg
open Cslib.Probability
open Finset

/-! ## Shared Canonical Layout and Framing Helpers -/

/-- Canonical scratch header slot `workTmpHdrOffOf P` ends strictly before `forestBitOffOf P`,
which in turn lies strictly inside `layoutTotalBits h`. -/
theorem canonical_workTmpHdr_bounds {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    workTmpHdrOffOf P + leafHdrBits P < forestBitOffOf P ∧
    forestBitOffOf P < layoutTotalBits h :=
  ⟨(canonical_region_order h).wth_fbo, forestBitOff_lt_layoutTotalBits h⟩

private theorem canonical_desc_bounds {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) :
    let P := canonicalSchedule h
    0 < descFieldBits P ∧ descFieldBits P ≤ w ∧
    descBaseOffOf P + (P.depth + 1) * (24 * descFieldBits P) ≤ workTmpHdrOffOf P := by
  intro P
  have hn2 := h.two_le_n
  have h2n := h.two_mul_n_le_univ
  have hfb_pos : 0 < descFieldBits P := by
    dsimp only [descFieldBits, P]
    rw [canonicalSchedule_univ]
    exact Nat.clog_pos Nat.one_lt_two (by omega)
  have hfb_w : descFieldBits P ≤ w := by
    dsimp only [descFieldBits, P]
    rw [canonicalSchedule_univ]
    exact Nat.clog_le_of_le_pow hU
  have hle : descBaseOffOf P + (P.depth + 1) * (24 * descFieldBits P) ≤ workTmpHdrOffOf P := by
    dsimp only [workTmpHdrOffOf, leafSpillHdrBaseOffOf, leafSub2BaseOffOf, sub3BaseOffOf,
      metaRegionOffOf, waitRegionOffOf, altSeedRegionOffOf, seedRegionOffOf, dfsTabOffOf,
      dfsScratchOffOf]
    omega
  exact ⟨hfb_pos, hfb_w, hle⟩

private theorem canonical_desc_bd_le {U V n R p_min q_min p_max q_max w m : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    (hm : m ≤ (canonicalSchedule h).depth) :
    descBaseOffOf (canonicalSchedule h) + (m + 1) * (24 * descFieldBits (canonicalSchedule h)) ≤
      forestBitOffOf (canonicalSchedule h) := by
  have hdesc := (canonical_desc_bounds h hU).2.2
  have hwth := (canonical_workTmpHdr_bounds h).1
  have hm' := Nat.mul_le_mul_right (24 * descFieldBits (canonicalSchedule h))
    (Nat.add_le_add_right hm 1)
  omega

private theorem canonical_levelDescAccessPre {U V n R p_min q_min p_max q_max w base m : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (htab : ClmulTabRep ((canonicalTreeLayout h w base).dfs.sc.clmulBase)
      (clmulChunkBits (canonicalSchedule h).cap) w s.mem)
    (hm : m ≤ (canonicalSchedule h).depth) :
    let tl := canonicalTreeLayout h w base
    LevelDescAccessPre w ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits, w, m⟩ s := by
  have hrdy := canonical_seedEvalReady_forest h hU hfr htab
  obtain ⟨hfb_pos, hfb_w, _⟩ := canonical_desc_bounds h hU
  have hbd := canonical_desc_bd_le h hU hm
  have hfit_tb := hrdy.hfit_tb
  refine ⟨forestBitOffOf (canonicalSchedule h), rfl, hfb_pos, hfb_w, hbd, ?_, hrdy.hfr_st⟩
  dsimp only [canonicalTreeLayout, mkCanonicalDfsEnv]
  fits

/-! ## Section 1: Inner-Node Environment Builder (`buildNodeInnerEnvGenProg`) -/

/-- Six-word runtime environment for `buildNodeInnerEnvGenProg`. -/
structure InnerEnvParams where
  /-- Base word address of the unified bitstream. -/
  streamBase : ℕ
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Starting bit offset of the `LevelDesc` table in `streamBase`. -/
  descBaseOff : ℕ
  /-- Uniform bit width of each `LevelDesc` field. -/
  descFieldBits : ℕ
  /-- Base bit offset of the inner-node payload region. -/
  payloadBaseOff : ℕ
  /-- Value bit width `Nat.clog 2 valBound`. -/
  valBits : ℕ
  deriving DecidableEq

/-- Faithful `6`-word encoding of `InnerEnvParams`. -/
word_enc_structure encInnerEnvParams : InnerEnvParams where
  streamBase : wordWords, w : wordWords, descBaseOff : wordWords,
  descFieldBits : wordWords, payloadBaseOff : wordWords, valBits : wordWords

instance : WordEncoding InnerEnvParams := ⟨6, encInnerEnvParams⟩

/-- Project the `6`-word `InnerEnvParams` from `tl : TreeLayout`. -/
@[expose] def innerParamsOf (tl : TreeLayout) : InnerEnvParams :=
  ⟨tl.mm.streamBase, tl.mm.w, tl.dfs.descBaseOff, tl.dfs.descFieldBits,
    tl.dl.payloadBaseOff, tl.fe.valBits⟩

/-- Assemble `InnerTableEnv` for node `(ℓ, u)` from its decoded `LevelDesc` row `dℓ`. -/
@[expose] def innerEnvOfDesc (ip : InnerEnvParams) (u : ℕ) (dℓ : LevelDesc) : InnerTableEnv :=
  ⟨ip.w, ip.streamBase, dℓ.metaBaseOff + u * (dℓ.tableCap * (dℓ.idBits + 4)),
    ip.payloadBaseOff + dℓ.cumPayloadQuotBits + dℓ.cumPayloadSlots * ip.valBits +
      u * (dℓ.tableCap * (dℓ.quotBits + ip.valBits)),
    dℓ.tableCap, dℓ.idBits, dℓ.quotBits, ip.valBits⟩

/-- Build `nodeInnerTableEnv h w streamBase ℓ u` in registers from `LevelDesc` row `ℓ`
(`2 ≤ ℓ < depth`, `48` memory calls). -/
@[expose] def buildNodeInnerEnvGenProg : (InnerEnvParams × ℕ) × ℕ → Memory.Prog InnerTableEnv
  | ((ip, ℓ), u) => do
    let dℓ ← readLevelDescGenProg ⟨ip.streamBase, ip.descBaseOff, ip.descFieldBits, ip.w, ℓ⟩
    let mBits := dℓ.tableCap * (dℓ.idBits + 4)
    let capS := dℓ.tableCap * (dℓ.quotBits + ip.valBits)
    let pay0 := ip.payloadBaseOff + dℓ.cumPayloadQuotBits + dℓ.cumPayloadSlots * ip.valBits
    pure ⟨ip.w, ip.streamBase, dℓ.metaBaseOff + u * mBits, pay0 + u * capS, dℓ.tableCap,
      dℓ.idBits, dℓ.quotBits, ip.valBits⟩

/-- Safety domain for `buildNodeInnerEnvGenProg`. -/
@[expose] def BuildNodeInnerEnvPre (w : ℕ) : (InnerEnvParams × ℕ) × ℕ → Memory.State → Prop
  | ((ip, ℓ), u), s =>
    let loc : LevelDescLoc := ⟨ip.streamBase, ip.descBaseOff, ip.descFieldBits, ip.w, ℓ⟩
    LevelDescAccessPre w loc s ∧
    let dℓ := (Memory.spec 0).clientResult s (readLevelDescGenProg loc)
    let vb := ip.valBits
    Fits w (dℓ.idBits + 4) ∧ Fits w (dℓ.tableCap * (dℓ.idBits + 4)) ∧
    Fits w (dℓ.metaBaseOff + u * (dℓ.tableCap * (dℓ.idBits + 4))) ∧
    Fits w (dℓ.quotBits + vb) ∧ Fits w (dℓ.tableCap * (dℓ.quotBits + vb)) ∧
    Fits w (ip.payloadBaseOff + dℓ.cumPayloadQuotBits + dℓ.cumPayloadSlots * vb +
      u * (dℓ.tableCap * (dℓ.quotBits + vb)))

/-- Uniform parameter-free `Realizes .exact` certificate for `buildNodeInnerEnvGenProg`. -/
theorem realizes_buildNodeInnerEnvGen :
    Realizes .exact buildNodeInnerEnvGenProg
      (WordEncoding.encode (α := (InnerEnvParams × ℕ) × ℕ))
      (WordEncoding.encode (α := InnerTableEnv))
      BuildNodeInnerEnvPre (fun _ _ => 0) := by
  realize [realizes_readLevelDescGen]
  all_goals
    rcases d with ⟨⟨ip, ℓ⟩, u⟩
    obtain ⟨hrd_p, _, _, _, _, _, _⟩ := h
    first | exact hrd_p | fits

/-- State, cost (`48`), and result equations for `buildNodeInnerEnvGenProg`. -/
theorem buildNodeInnerEnv_state_and_cost (ip : InnerEnvParams) (ℓ u : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (buildNodeInnerEnvGenProg ((ip, ℓ), u)) = s ∧
    memoryCost (buildNodeInnerEnvGenProg ((ip, ℓ), u)) s = 48 ∧
    (Memory.spec 0).clientResult s (buildNodeInnerEnvGenProg ((ip, ℓ), u)) =
      innerEnvOfDesc ip u ((Memory.spec 0).clientResult s (readLevelDescGenProg
        ⟨ip.streamBase, ip.descBaseOff, ip.descFieldBits, ip.w, ℓ⟩)) := by
  have hs := readLevelDesc_state_and_cost
    ⟨ip.streamBase, ip.descBaseOff, ip.descFieldBits, ip.w, ℓ⟩ s
  dsimp only [buildNodeInnerEnvGenProg]
  refine ⟨?_, ?_, ?_⟩
  · rw [StateTransitionSpec.clientState_bind, hs.1, StateTransitionSpec.clientState_pure]
  · prog_cost [hs.1, hs.2.1]
  · rw [StateTransitionSpec.clientResult_bind, hs.1, StateTransitionSpec.clientResult_pure]
    rfl

/-- `Memory.FramedTriple` specification for `buildNodeInnerEnvGenProg` (`cost ≤ 48`, read-only
`∅`). -/
theorem buildNodeInnerEnvGenProg_framedTriple {w totalBits : ℕ} {ip : InnerEnvParams}
    {ℓ u : ℕ} {s : Memory.State} (hw_eq : ip.w = w) (hfb_pos : 0 < ip.descFieldBits)
    (hbd : ip.descBaseOff + (ℓ + 1) * (24 * ip.descFieldBits) ≤ totalBits)
    (hw_pos : 0 < w) (hfr : ip.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (buildNodeInnerEnvGenProg ((ip, ℓ), u)) 48 ∅ fun ie t =>
      ie = innerEnvOfDesc ip u (readLevelDescPure
        ⟨ip.streamBase, ip.descBaseOff, ip.descFieldBits, w, ℓ⟩ s.mem) ∧ t = s := by
  subst hw_eq
  dsimp only [buildNodeInnerEnvGenProg]
  have hrd := readLevelDesc_framedTriple
    (loc := ⟨ip.streamBase, ip.descBaseOff, ip.descFieldBits, ip.w, ℓ⟩) rfl hfb_pos hbd hw_pos hfr
  framed_triple

/-- Canonical specialization of `buildNodeInnerEnvGenProg` over `canonicalTreeLayout h w base` for
every inner node `(ℓ, u)` (`2 ≤ ℓ < depth`). -/
theorem buildNodeInnerEnv_canonical_spec {U V n R p_min q_min p_max q_max w base padCard ℓ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (h2 : 2 ≤ ℓ) (hlt : ℓ < (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let prog := buildNodeInnerEnvGenProg ((innerParamsOf tl, ℓ), u.val)
    BuildNodeInnerEnvPre w ((innerParamsOf tl, ℓ), u.val) s ∧
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s = 48 ∧
    (Memory.spec 0).clientResult s prog = nodeInnerTableEnv h w tl.mm.streamBase ℓ u.val ∧
    (nodeInnerTableEnv h w tl.mm.streamBase ℓ u.val).metaBitOff +
      innerMetaBits (nodeInnerTableEnv h w tl.mm.streamBase ℓ u.val) < workTmpHdrOffOf P ∧
    (nodeInnerTableEnv h w tl.mm.streamBase ℓ u.val).payloadBitOff +
      innerPayloadBits (nodeInnerTableEnv h w tl.mm.streamBase ℓ u.val) < layoutTotalBits h := by
  intro P tl prog
  have hrdy := canonical_seedEvalReady h hU hV hfr hrep.clmulRep
  obtain ⟨hfb_pos, _, _⟩ := canonical_desc_bounds h hU
  have hrd_pre := canonical_levelDescAccessPre h hU hfr hrep.clmulRep hlt.le
  have hwth_tb := (canonical_workTmpHdr_bounds h).1.le.trans (canonical_workTmpHdr_bounds h).2.le
  have hw_pos : 0 < w := lt_of_le_of_lt (Nat.zero_le _) hrdy.h2bTri_lt
  have hft := buildNodeInnerEnvGenProg_framedTriple (ip := innerParamsOf tl) (u := u.val)
    rfl hfb_pos ((canonical_desc_bd_le h hU hlt.le).trans (canonical_workTmpHdr_bounds h).2.le)
    hw_pos hrdy.hfr_st
  have hsc := buildNodeInnerEnv_state_and_cost (innerParamsOf tl) ℓ u.val s
  have hd_res := (readLevelDesc_state_and_cost
    ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits, w, ℓ⟩ s).2.2
  have hd_eq : readLevelDescPure
      ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits, w, ℓ⟩ s.mem =
      mkCanonicalLevelDesc P (canonicalLayoutOffsets P) P.cap ℓ := hrep.descRep ℓ hlt.le
  obtain ⟨hmbd, _, hpbd⟩ :=
    canonical_nodeInner_bounds (w := w) (streamBase := tl.mm.streamBase) h h2 hlt u
  have hir := hrep.innerRep ℓ h2 hlt u
  have h2m : P.tableCap ℓ * (P.idBits ℓ + 4) ≤ w := by
    have := hir.metaRep.two_cap_le_w
    dsimp only [nodeInnerTableEnv] at this
    exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ Nat.two_pos)).trans this
  have hid_w : P.idBits ℓ + 4 ≤ w := hir.metaRep.id_le_w
  have h2w_lt := Nat.two_mul_lt_two_pow (by omega : 3 ≤ w)
  have hqv_le : Nat.clog 2 (P.quotUniv ℓ) + Nat.clog 2 P.valBound ≤ 2 * w := by
    have := hir.quotBits_le_w
    have := hir.valBits_le_w
    dsimp only [nodeInnerTableEnv, P] at *
    omega
  have hfit_tb := hrdy.hfit_tb
  have hcapS_fit : Fits w (P.tableCap ℓ * (Nat.clog 2 (P.quotUniv ℓ) + Nat.clog 2 P.valBound)) := by
    dsimp only [nodeInnerTableEnv, innerPayloadBits, innerSlotBits, P] at hpbd ⊢
    fits
  refine ⟨⟨hrd_pre, ?_⟩, hsc.1, hft.validHistory, hsc.2.1, ?_, hmbd, hpbd⟩
  · dsimp only [innerParamsOf]
    rw [show tl.mm.w = w from rfl, hd_res, hd_eq]
    dsimp only [tl, canonicalTreeLayout, canonicalMinimapEnv, canonicalRootForestEnv,
      mkCanonicalLevelDesc, canonicalLayoutOffsets, P]
    simp only [ite_eq_left (by omega : 1 ≤ ℓ)]
    dsimp only [nodeInnerTableEnv, innerMetaBits, nodeInnerMetaBits, innerPayloadBits,
      innerSlotBits, tl, canonicalTreeLayout, canonicalMinimapEnv, P] at hmbd hpbd hwth_tb ⊢
    refine ⟨by fits, by fits, by fits, by fits, hcapS_fit, by fits⟩
  · dsimp only [prog]
    rw [hsc.2.2]
    dsimp only [innerParamsOf]
    rw [show tl.mm.w = w from rfl, hd_res, hd_eq]
    dsimp only [innerEnvOfDesc, tl, canonicalTreeLayout, canonicalMinimapEnv,
      canonicalRootForestEnv, mkCanonicalLevelDesc, canonicalLayoutOffsets, nodeInnerTableEnv,
      nodeInnerMetaBits, P]
    simp only [ite_eq_left (by omega : 1 ≤ ℓ)]

/-! ## Section 2: Node Waiting-List Environment Builder (`buildNodeWaitEnvGenProg`) -/

/-- Five-word runtime environment for `buildNodeWaitEnvGenProg`. -/
structure WaitEnvParams where
  /-- Base word address of the unified bitstream. -/
  streamBase : ℕ
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Starting bit offset of the `LevelDesc` table in `streamBase`. -/
  descBaseOff : ℕ
  /-- Uniform bit width of each `LevelDesc` field. -/
  descFieldBits : ℕ
  /-- Tree depth `P.depth`. -/
  depth : ℕ
  deriving DecidableEq

/-- Faithful `5`-word encoding of `WaitEnvParams`. -/
word_enc_structure encWaitEnvParams : WaitEnvParams where
  streamBase : wordWords, w : wordWords, descBaseOff : wordWords,
  descFieldBits : wordWords, depth : wordWords

instance : WordEncoding WaitEnvParams := ⟨5, encWaitEnvParams⟩

/-- Project the `5`-word `WaitEnvParams` from `tl : TreeLayout`. -/
@[expose] def waitParamsOf (tl : TreeLayout) : WaitEnvParams :=
  ⟨tl.mm.streamBase, tl.mm.w, tl.dfs.descBaseOff, tl.dfs.descFieldBits, tl.dfs.depth⟩

private def readDescIdBitsGenProg (loc : LevelDescLoc) : Memory.Prog ℕ := do
  let d ← readLevelDescGenProg loc
  pure d.idBits

private theorem realizes_readDescIdBitsGen :
    Realizes .exact readDescIdBitsGenProg
      (WordEncoding.encode (α := LevelDescLoc)) (WordEncoding.encode (α := ℕ))
      LevelDescAccessPre (fun _ _ => 0) := by
  realize [realizes_readLevelDescGen]
  exact h

private theorem readLevelDesc_bind_sc {α : Type} (loc : LevelDescLoc) (f : LevelDesc → α)
    (s : Memory.State) :
    (Memory.spec 0).clientState s (readLevelDescGenProg loc >>= fun d => pure (f d)) = s ∧
    memoryCost (readLevelDescGenProg loc >>= fun d => pure (f d)) s = 48 ∧
    (Memory.spec 0).clientResult s (readLevelDescGenProg loc >>= fun d => pure (f d)) =
      f (readLevelDescPure loc s.mem) := by
  have hs := readLevelDesc_state_and_cost loc s
  refine ⟨?_, ?_, ?_⟩
  · rw [StateTransitionSpec.clientState_bind, hs.1, StateTransitionSpec.clientState_pure]
  · prog_cost [hs.1, hs.2.1]
  · rw [StateTransitionSpec.clientResult_bind, hs.1, StateTransitionSpec.clientResult_pure, hs.2.2]

private theorem readDescIdBits_state_and_cost (loc : LevelDescLoc) (s : Memory.State) :
    (Memory.spec 0).clientState s (readDescIdBitsGenProg loc) = s ∧
    memoryCost (readDescIdBitsGenProg loc) s = 48 ∧
    (Memory.spec 0).clientResult s (readDescIdBitsGenProg loc) =
      (readLevelDescPure loc s.mem).idBits :=
  readLevelDesc_bind_sc loc LevelDesc.idBits s

private theorem readDescIdBitsGenProg_framedTriple {w totalBits : ℕ} {loc : LevelDescLoc}
    {s : Memory.State} (hw_eq : loc.wordBits = w) (hfb_pos : 0 < loc.fieldBits)
    (hbd : loc.descBaseOff + (loc.level + 1) * (24 * loc.fieldBits) ≤ totalBits)
    (hw_pos : 0 < w) (hfr : loc.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (readDescIdBitsGenProg loc) 48 ∅ fun idb t =>
      idb = (readLevelDescPure loc s.mem).idBits ∧ t = s := by
  dsimp only [readDescIdBitsGenProg]
  have hrd := readLevelDesc_framedTriple hw_eq hfb_pos hbd hw_pos hfr
  framed_triple

private def readWaitEndOffGenProg : WaitEnvParams × ℕ → Memory.Prog ℕ
  | (wp, ℓ) =>
    if ℓ < wp.depth then do
      let lnext ← pure (ℓ + 1)
      let dn ← readLevelDescGenProg ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, lnext⟩
      pure dn.waitBaseOff
    else do
      let l2 ← pure 2
      let d2 ← readLevelDescGenProg ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, l2⟩
      pure d2.metaBaseOff

private def ReadWaitEndOffPre (w : ℕ) : WaitEnvParams × ℕ → Memory.State → Prop
  | (wp, ℓ), s =>
    (ℓ < wp.depth → Fits w (ℓ + 1) ∧
      LevelDescAccessPre w ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ + 1⟩ s) ∧
    (¬ ℓ < wp.depth →
      Fits w 2 ∧ LevelDescAccessPre w ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, 2⟩ s)

private theorem realizes_readWaitEndOffGen :
    Realizes .exact readWaitEndOffGenProg
      (WordEncoding.encode (α := WaitEnvParams × ℕ)) (WordEncoding.encode (α := ℕ))
      ReadWaitEndOffPre (fun _ _ => 0) := by
  realize [realizes_readLevelDescGen]
  all_goals
    rcases d with ⟨wp, ℓ⟩
    obtain ⟨hr_lt, hr_ge⟩ := h
    first
    | exact (hr_lt ‹_›).1 | exact (hr_lt ‹_›).2
    | exact (hr_ge ‹_›).1 | exact (hr_ge ‹_›).2

private theorem readWaitEndOff_state_and_cost (wp : WaitEnvParams) (ℓ : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (readWaitEndOffGenProg (wp, ℓ)) = s ∧
    memoryCost (readWaitEndOffGenProg (wp, ℓ)) s = 48 ∧
    (Memory.spec 0).clientResult s (readWaitEndOffGenProg (wp, ℓ)) =
      if ℓ < wp.depth then
        (readLevelDescPure
          ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ + 1⟩ s.mem).waitBaseOff
      else
        (readLevelDescPure
          ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, 2⟩ s.mem).metaBaseOff := by
  dsimp only [readWaitEndOffGenProg]
  split_ifs with hlt <;>
  · simp only [pure_bind]
    exact readLevelDesc_bind_sc _ _ s

private theorem readWaitEndOffGenProg_framedTriple {w totalBits : ℕ} {wp : WaitEnvParams} {ℓ : ℕ}
    {s : Memory.State} (hw_eq : wp.w = w) (hfb_pos : 0 < wp.descFieldBits)
    (hbd_lt : ℓ < wp.depth → wp.descBaseOff + (ℓ + 2) * (24 * wp.descFieldBits) ≤ totalBits)
    (hbd_ge : ¬ ℓ < wp.depth → wp.descBaseOff + 3 * (24 * wp.descFieldBits) ≤ totalBits)
    (hw_pos : 0 < w) (hfr : wp.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (readWaitEndOffGenProg (wp, ℓ)) 48 ∅ fun endOff t =>
      endOff = (if ℓ < wp.depth then
        (readLevelDescPure ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, w, ℓ + 1⟩
          s.mem).waitBaseOff
      else
        (readLevelDescPure ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, w, 2⟩
          s.mem).metaBaseOff) ∧ t = s := by
  subst hw_eq
  dsimp only [readWaitEndOffGenProg]
  by_cases hlt : ℓ < wp.depth
  · rw [ite_eq_left hlt, pure_bind]
    have hrd := readLevelDesc_framedTriple
      (loc := ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ + 1⟩) rfl hfb_pos
      (hbd_lt hlt) hw_pos hfr
    framed_triple
    exact ⟨(ite_eq_left hlt).symm, rfl⟩
  · rw [ite_eq_right hlt, pure_bind]
    have hrd := readLevelDesc_framedTriple
      (loc := ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, 2⟩) rfl hfb_pos
      (hbd_ge hlt) hw_pos hfr
    framed_triple
    exact ⟨(ite_eq_right hlt).symm, rfl⟩

/-- Assemble `WaitListEnv` for node `(ℓ, u)` from parent `idPrev`, row `dℓ`, and region boundary
`endOff`. -/
@[expose] def waitEnvOfDesc (wp : WaitEnvParams) (u idPrev : ℕ) (dℓ : LevelDesc) (endOff : ℕ) :
    WaitListEnv :=
  let wCap := dℓ.nHigh - dℓ.nLow
  let sliceBits := (endOff - dℓ.waitBaseOff) >>> dℓ.cumBranchBits
  ⟨wp.w, wp.streamBase, dℓ.waitBaseOff + u * sliceBits, wCap,
    sliceBits - wCap * (dℓ.idBits + 4) - wCap * idPrev, dℓ.idBits, idPrev⟩

/-- Build `nodeWaitEnv P w streamBase ℓ u` in registers from `LevelDesc` rows (`2 ≤ ℓ ≤ depth`,
`144` memory calls). -/
def buildNodeWaitEnvGenProg : (WaitEnvParams × ℕ) × ℕ → Memory.Prog WaitListEnv
  | ((wp, ℓ), u) => do
    let idPrev ←
      readDescIdBitsGenProg ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ - 1⟩
    let dℓ ← readLevelDescGenProg ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ⟩
    let endOff ← readWaitEndOffGenProg (wp, ℓ)
    let wCap := dℓ.nHigh - dℓ.nLow
    let sliceBits := (endOff - dℓ.waitBaseOff) >>> dℓ.cumBranchBits
    let cntBits := sliceBits - wCap * (dℓ.idBits + 4) - wCap * idPrev
    pure ⟨wp.w, wp.streamBase, dℓ.waitBaseOff + u * sliceBits, wCap, cntBits, dℓ.idBits, idPrev⟩

/-- Safety domain for `buildNodeWaitEnvGenProg`. -/
@[expose] def BuildNodeWaitEnvPre (w : ℕ) : (WaitEnvParams × ℕ) × ℕ → Memory.State → Prop
  | ((wp, ℓ), u), s =>
    let locPrev : LevelDescLoc := ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ - 1⟩
    let locCur : LevelDescLoc := ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ⟩
    let locNext : LevelDescLoc := ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ + 1⟩
    let loc2 : LevelDescLoc := ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, 2⟩
    1 ≤ ℓ ∧ LevelDescAccessPre w locPrev s ∧ LevelDescAccessPre w locCur s ∧
    (ℓ < wp.depth → Fits w (ℓ + 1) ∧ LevelDescAccessPre w locNext s) ∧
    (¬ ℓ < wp.depth → Fits w 2 ∧ LevelDescAccessPre w loc2 s) ∧
    let idPrev := (readLevelDescPure locPrev s.mem).idBits
    let dℓ := readLevelDescPure locCur s.mem
    let endOff := if ℓ < wp.depth then (readLevelDescPure locNext s.mem).waitBaseOff
      else (readLevelDescPure loc2 s.mem).metaBaseOff
    let wCap := dℓ.nHigh - dℓ.nLow
    let sliceBits := (endOff - dℓ.waitBaseOff) >>> dℓ.cumBranchBits
    dℓ.nLow ≤ dℓ.nHigh ∧ dℓ.waitBaseOff ≤ endOff ∧ Fits w endOff ∧ dℓ.cumBranchBits < w ∧
    Fits w (dℓ.idBits + 4) ∧ wCap * (dℓ.idBits + 4) + wCap * idPrev ≤ sliceBits ∧
    Fits w (dℓ.waitBaseOff + u * sliceBits)

/-- Uniform parameter-free `Realizes .exact` certificate for `buildNodeWaitEnvGenProg`. -/
theorem realizes_buildNodeWaitEnvGen :
    Realizes .exact buildNodeWaitEnvGenProg
      (WordEncoding.encode (α := (WaitEnvParams × ℕ) × ℕ)) (WordEncoding.encode (α := WaitListEnv))
      BuildNodeWaitEnvPre (fun _ _ => 0) := by
  realize [realizes_readDescIdBitsGen, realizes_readLevelDescGen, realizes_readWaitEndOffGen]
  all_goals
    rcases d with ⟨⟨wp, ℓ⟩, u⟩
    dsimp only at *
    obtain ⟨h1ℓ, hr_prev, hr_cur, hr_lt, hr_ge, hnl_nh, hw_end,
      hfit_end, hcbb_w, hib4, hsub_le, hfit_woff⟩ := h
    repeat rw [(readDescIdBits_state_and_cost _ _).1] at *
    repeat rw [(readLevelDesc_state_and_cost _ _).1] at *
    repeat rw [(readDescIdBits_state_and_cost _ _).2.2] at *
    repeat rw [(readLevelDesc_state_and_cost _ _).2.2] at *
    repeat rw [(readWaitEndOff_state_and_cost _ _ _).2.2] at *
    have hsh : ((if ℓ < wp.depth then
        (readLevelDescPure
          ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ + 1⟩ s.mem).waitBaseOff
        else (readLevelDescPure
          ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, 2⟩ s.mem).metaBaseOff) -
        (readLevelDescPure
          ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ⟩ s.mem).waitBaseOff) >>>
        (readLevelDescPure
          ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ⟩ s.mem).cumBranchBits ≤
        (if ℓ < wp.depth then
          (readLevelDescPure
            ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ + 1⟩ s.mem).waitBaseOff
        else (readLevelDescPure
          ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, 2⟩ s.mem).metaBaseOff) :=
      (Nat.shiftRight_le _ _).trans (Nat.sub_le _ _)
    first
    | exact h1ℓ | exact hr_prev | exact hr_cur
    | exact ⟨hr_lt, hr_ge⟩ | exact hnl_nh | exact hw_end | fits | omega

/-- Exact `Memory.spec 0` state, cost (`144`), and result equations for `buildNodeWaitEnvGenProg`.
-/
theorem buildNodeWaitEnv_state_and_cost (wp : WaitEnvParams) (ℓ u : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (buildNodeWaitEnvGenProg ((wp, ℓ), u)) = s ∧
    memoryCost (buildNodeWaitEnvGenProg ((wp, ℓ), u)) s = 144 ∧
    (Memory.spec 0).clientResult s (buildNodeWaitEnvGenProg ((wp, ℓ), u)) =
      waitEnvOfDesc wp u
        ((readLevelDescPure ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ - 1⟩
          s.mem).idBits)
        (readLevelDescPure ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ⟩ s.mem)
        (if ℓ < wp.depth then
          (readLevelDescPure
            ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ + 1⟩ s.mem).waitBaseOff
        else
          (readLevelDescPure
            ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, 2⟩ s.mem).metaBaseOff) := by
  have hi := readDescIdBits_state_and_cost
    ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ - 1⟩ s
  have hd := readLevelDesc_state_and_cost
    ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ⟩ s
  have he := readWaitEndOff_state_and_cost wp ℓ s
  dsimp only [buildNodeWaitEnvGenProg]
  refine ⟨?_, ?_, ?_⟩
  · rw [StateTransitionSpec.clientState_bind, hi.1,
      StateTransitionSpec.clientState_bind, hd.1,
      StateTransitionSpec.clientState_bind, he.1, StateTransitionSpec.clientState_pure]
  · prog_cost [hi.1, hi.2.1, hd.1, hd.2.1, he.1, he.2.1]
  · rw [StateTransitionSpec.clientResult_bind, hi.2.2, hi.1,
      StateTransitionSpec.clientResult_bind, hd.2.2, hd.1,
      StateTransitionSpec.clientResult_bind, he.2.2, he.1, StateTransitionSpec.clientResult_pure]
    rfl

/-- `Memory.FramedTriple` specification for `buildNodeWaitEnvGenProg` (`cost ≤ 144`, read-only
`∅`). -/
theorem buildNodeWaitEnvGenProg_framedTriple {w totalBits : ℕ} {wp : WaitEnvParams}
    {ℓ u : ℕ} {s : Memory.State} (hw_eq : wp.w = w) (hfb_pos : 0 < wp.descFieldBits)
    (hbd : wp.descBaseOff + (ℓ + 1) * (24 * wp.descFieldBits) ≤ totalBits)
    (hbd_lt : ℓ < wp.depth → wp.descBaseOff + (ℓ + 2) * (24 * wp.descFieldBits) ≤ totalBits)
    (hbd_ge : ¬ ℓ < wp.depth → wp.descBaseOff + 3 * (24 * wp.descFieldBits) ≤ totalBits)
    (hw_pos : 0 < w) (hfr : wp.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (buildNodeWaitEnvGenProg ((wp, ℓ), u)) 144 ∅ fun we t =>
      we = waitEnvOfDesc wp u
        ((readLevelDescPure
          ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, w, ℓ - 1⟩ s.mem).idBits)
        (readLevelDescPure ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, w, ℓ⟩ s.mem)
        (if ℓ < wp.depth then
          (readLevelDescPure
            ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, w, ℓ + 1⟩ s.mem).waitBaseOff
        else
          (readLevelDescPure
            ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, w, 2⟩ s.mem).metaBaseOff) ∧
        t = s := by
  subst hw_eq
  dsimp only [buildNodeWaitEnvGenProg]
  have hbd_prev : wp.descBaseOff + (ℓ - 1 + 1) * (24 * wp.descFieldBits) ≤ totalBits :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) hbd
  have hi := readDescIdBitsGenProg_framedTriple
    (loc := ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ - 1⟩)
    rfl hfb_pos hbd_prev hw_pos hfr
  have hd := readLevelDesc_framedTriple
    (loc := ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ⟩)
    rfl hfb_pos hbd hw_pos hfr
  have he := readWaitEndOffGenProg_framedTriple (wp := wp) rfl hfb_pos hbd_lt hbd_ge hw_pos hfr
  framed_triple

private theorem canonical_wait_bounds {U V n R p_min q_min p_max q_max w base ℓ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hdesc : LevelDescTableRep (canonicalSchedule h)
      (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase
      (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w (canonicalSchedule h).cap s.mem)
    (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    (if ℓ < P.depth then
      (readLevelDescPure ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits, w, ℓ + 1⟩
        s.mem).waitBaseOff
    else
      (readLevelDescPure ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits, w, 2⟩
        s.mem).metaBaseOff) =
      waitBaseOffOf P ℓ + P.numNodes ℓ * nodeWaitSliceBits P ℓ ∧
    (nodeWaitEnv P w tl.mm.streamBase ℓ u.val).waitBitOff +
      waitSliceBits (nodeWaitEnv P w tl.mm.streamBase ℓ u.val) < workTmpHdrOffOf P ∧
    P.cumBranchBits ℓ < w ∧ Fits w (P.idBits ℓ + 4) ∧
    (P.numNodes ℓ * nodeWaitSliceBits P ℓ) >>> P.cumBranchBits ℓ = nodeWaitSliceBits P ℓ ∧
    waitBaseOffOf P ℓ + P.numNodes ℓ * nodeWaitSliceBits P ℓ < workTmpHdrOffOf P := by
  intro P tl
  have hm2_eq : metaBaseOffOf P 2 = metaRegionOffOf P := by
    dsimp only [metaBaseOffOf, levelInnerMetaSliceBits]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_zero]
  change ℓ ≤ P.depth at hℓ
  have hend_val :
      (if ℓ < P.depth then
        (readLevelDescPure ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits, w, ℓ + 1⟩
          s.mem).waitBaseOff
      else
        (readLevelDescPure ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits, w, 2⟩
          s.mem).metaBaseOff) =
        waitBaseOffOf P ℓ + P.numNodes ℓ * nodeWaitSliceBits P ℓ := by
    by_cases hlt : ℓ < P.depth
    · rw [ite_eq_left hlt, hdesc (ℓ + 1) hlt]
      dsimp only [mkCanonicalLevelDesc, canonicalLayoutOffsets, waitBaseOffOf, levelWaitSliceBits]
      rw [Finset.sum_range_succ, ite_eq_left ⟨h2, hℓ⟩, Nat.add_assoc]
    · obtain rfl : ℓ = P.depth := by omega
      rw [ite_eq_right (lt_irrefl _), hdesc 2 P.two_le_depth]
      dsimp only [mkCanonicalLevelDesc, canonicalLayoutOffsets]
      rw [hm2_eq]
      dsimp only [waitBaseOffOf, metaRegionOffOf, levelWaitSliceBits]
      rw [Finset.sum_range_succ, ite_eq_left ⟨h2, le_rfl⟩, Nat.add_assoc]
  obtain ⟨hwbd, hw_wth⟩ :=
    canonical_waitLevel_bounds (w := w) (streamBase := tl.mm.streamBase) h h2 hℓ u
  have hn2 := h.two_le_n
  have h2n := h.two_mul_n_le_univ
  have hcbb_w : P.cumBranchBits ℓ < w :=
    (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
      (((P.numNodes_le_cap hℓ).trans_eq (canonicalSchedule_cap h)).trans_lt (by omega))
  have h4_pow : 4 ≤ 2 ^ P.idBits ℓ :=
    ((by decide : 4 ≤ 256 ^ 9).trans (le_of_le_of_eq
      (canonical_nFloor_ge_pow_256 h (le_of_le_of_eq hℓ (canonicalSchedule_depth h)))
      (canonicalSchedule_nFloor_eq h ℓ).symm)).trans
      ((Nat.le_add_right _ _).trans (P.nHigh_le_two_pow_idBits ℓ (by omega) hℓ))
  have hib_lt : P.idBits ℓ < 2 ^ P.idBits ℓ := Nat.lt_two_pow_self
  have h2u : 2 * 2 ^ P.idBits ℓ < U := two_mul_two_pow_idBits_lt_univ h (by omega) hℓ
  have hib4_fit : Fits w (P.idBits ℓ + 4) := show P.idBits ℓ + 4 < 2 ^ w by omega
  have hsh_eq : (P.numNodes ℓ * nodeWaitSliceBits P ℓ) >>> P.cumBranchBits ℓ =
      nodeWaitSliceBits P ℓ :=
    (Nat.shiftRight_eq_div_pow _ _).trans (Nat.mul_div_right _ (Nat.two_pow_pos _))
  exact ⟨hend_val, hwbd, hcbb_w, hib4_fit, hsh_eq, hw_wth⟩

/-- Raw canonical specialization of `buildNodeWaitEnvGenProg` over `canonicalTreeLayout h w base`
for every node `(ℓ, u)` (`2 ≤ ℓ ≤ depth`), requiring only `U ≤ 2 ^ w`, the pre-forest bitstream
frontier bound, and `LevelDescTableRep` (no `TreeMemRep` or `ClmulTabRep`). -/
theorem buildNodeWaitEnv_raw_spec {U V n R p_min q_min p_max q_max w base ℓ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s.frontier)
    (hdesc : LevelDescTableRep (canonicalSchedule h)
      (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase
      (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w (canonicalSchedule h).cap s.mem)
    (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let prog := buildNodeWaitEnvGenProg ((waitParamsOf tl, ℓ), u.val)
    BuildNodeWaitEnvPre w ((waitParamsOf tl, ℓ), u.val) s ∧
    Memory.FramedTriple w s prog 144 ∅
      (fun we t => we = nodeWaitEnv P w tl.mm.streamBase ℓ u.val ∧ t = s) ∧
    (nodeWaitEnv P w tl.mm.streamBase ℓ u.val).waitBitOff +
      waitSliceBits (nodeWaitEnv P w tl.mm.streamBase ℓ u.val) < workTmpHdrOffOf P := by
  intro P tl prog
  obtain ⟨hfb_pos, hfb_w, hdesc_le⟩ := canonical_desc_bounds h hU
  obtain ⟨_, _, hfbo_lt⟩ := forestBitOff_slack_and_lt h
  have hfit_fbo : Fits w (forestBitOffOf P) := hfbo_lt.trans_le hU
  have hw_pos : 0 < w := lt_of_lt_of_le hfb_pos hfb_w
  have hrd_pre (m : ℕ) (hm : m ≤ P.depth) :
      LevelDescAccessPre w
        ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits, w, m⟩ s :=
    ⟨forestBitOffOf P, rfl, hfb_pos, hfb_w, canonical_desc_bd_le h hU hm,
      (canonical_desc_bd_le h hU hm).trans_lt hfit_fbo, hfr⟩
  have hft := buildNodeWaitEnvGenProg_framedTriple (wp := waitParamsOf tl) (u := u.val) rfl
    hfb_pos (canonical_desc_bd_le h hU hℓ) (fun hlt => canonical_desc_bd_le h hU hlt)
    (fun _ => canonical_desc_bd_le h hU P.two_le_depth) hw_pos hfr
  obtain ⟨hend_val, hwbd, hcbb_w, hib4_fit, hsh_eq, hw_wth⟩ :=
    canonical_wait_bounds hU hdesc h2 hℓ u
  have hwth_fbo := (canonical_workTmpHdr_bounds h).1
  have hend_fit : Fits w (waitBaseOffOf P ℓ + P.numNodes ℓ * nodeWaitSliceBits P ℓ) := by fits
  have hread_end_lt : ℓ < (waitParamsOf tl).depth → Fits w (ℓ + 1) ∧
      LevelDescAccessPre w ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits, w, ℓ + 1⟩
        s := fun hlt => ⟨by
      have hmul := Nat.le_mul_of_pos_right (P.depth + 1) (Nat.mul_pos (by decide : 0 < 24) hfb_pos)
      dsimp only [P] at *
      fits, hrd_pre (ℓ + 1) hlt⟩
  have hread_end_ge : ¬ ℓ < (waitParamsOf tl).depth → Fits w 2 ∧
      LevelDescAccessPre w ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits, w, 2⟩ s :=
    fun _ => ⟨by fits, hrd_pre 2 P.two_le_depth⟩
  have hl_sub : ℓ - 1 ≤ P.depth := Nat.sub_le_of_le_add (hℓ.trans (Nat.le_succ _))
  have hite : ∀ a b : ℕ,
      (if ℓ < (waitParamsOf tl).depth then a else b) = if ℓ < P.depth then a else b :=
    fun _ _ => rfl
  refine ⟨⟨by omega, hrd_pre (ℓ - 1) hl_sub, hrd_pre ℓ hℓ,
    hread_end_lt, hread_end_ge, ?_⟩,
    hft.mono le_rfl fun _ _ ⟨hwe, ht⟩ => ⟨hwe.trans ?_, ht⟩, hwbd⟩
  · rw [hite]
    dsimp only [waitParamsOf]
    rw [show tl.mm.w = w from rfl, hdesc (ℓ - 1) hl_sub, hdesc ℓ hℓ, hend_val]
    dsimp only [tl, canonicalTreeLayout, canonicalMinimapEnv, mkCanonicalLevelDesc,
      canonicalLayoutOffsets]
    rw [ite_eq_left (by omega : 1 ≤ ℓ - 1), ite_eq_left (by omega : 1 ≤ ℓ),
      Nat.add_sub_cancel_left, hsh_eq, P.nHigh_sub_nLow (by omega) hℓ]
    dsimp only [nodeWaitEnv, waitSliceBits, nodeWaitSliceBits, P] at hwbd hend_fit ⊢
    exact ⟨P.nLow_le_nHigh ℓ, Nat.le_add_right _ _, hend_fit, hcbb_w, hib4_fit, by omega, by fits⟩
  · rw [hite]
    dsimp only [waitParamsOf]
    rw [show tl.mm.w = w from rfl, hdesc (ℓ - 1) hl_sub, hdesc ℓ hℓ, hend_val]
    dsimp only [waitEnvOfDesc, tl, canonicalTreeLayout, canonicalMinimapEnv,
      mkCanonicalLevelDesc, canonicalLayoutOffsets, nodeWaitEnv]
    rw [ite_eq_left (by omega : 1 ≤ ℓ - 1), ite_eq_left (by omega : 1 ≤ ℓ),
      Nat.add_sub_cancel_left, hsh_eq, P.nHigh_sub_nLow (by omega) hℓ]
    congr 1
    dsimp only [nodeWaitSliceBits, P]
    omega

/-- Canonical specialization of `buildNodeWaitEnvGenProg` over `canonicalTreeLayout h w base` for
every node `(ℓ, u)` (`2 ≤ ℓ ≤ depth`). -/
theorem buildNodeWaitEnv_canonical_spec {U V n R p_min q_min p_max q_max w base padCard ℓ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let prog := buildNodeWaitEnvGenProg ((waitParamsOf tl, ℓ), u.val)
    BuildNodeWaitEnvPre w ((waitParamsOf tl, ℓ), u.val) s ∧
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s = 144 ∧
    (Memory.spec 0).clientResult s prog = nodeWaitEnv P w tl.mm.streamBase ℓ u.val ∧
    (nodeWaitEnv P w tl.mm.streamBase ℓ u.val).waitBitOff +
      waitSliceBits (nodeWaitEnv P w tl.mm.streamBase ℓ u.val) < workTmpHdrOffOf P := by
  obtain ⟨hpre, hft, hwbd⟩ := buildNodeWaitEnv_raw_spec hU
    (canonical_seedEvalReady_forest h hU hfr hrep.clmulRep).hfr_st hrep.descRep h2 hℓ u
  obtain ⟨_, hcost, _⟩ := buildNodeWaitEnv_state_and_cost
    (waitParamsOf (canonicalTreeLayout h w base)) ℓ u.val s
  obtain ⟨hvh, _, _, hres, hst⟩ := framedTriple_iff_realization.mp hft
  exact ⟨hpre, hst, hvh, hcost, hres, hwbd⟩

/-! ## Section 3: Canonical Split-Leaf Header Staging (`stageLeaf_canonical_spec`) -/

private theorem canonical_leaf_sub_pre {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    (s : Memory.State)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)) :
    LeafSubBitOffPre w ((canonicalTreeLayout h w base).leafStageEnv, u.val) s := by
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  have hn2 := h.two_le_n
  have h2nU := h.two_mul_n_le_univ
  have h2w : 2 ≤ w :=
    (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp (show 2 ^ 2 ≤ 2 ^ w by omega)
  obtain ⟨_, _, hfbo_lt⟩ := forestBitOff_slack_and_lt h
  have hfit_fbo : Fits w (forestBitOffOf P) := hfbo_lt.trans_le hU
  have hsub_fbo : leafSubBitOff tl.leafStageEnv u.val ≤ forestBitOffOf P :=
    (Nat.le_add_right _ _).trans
      ((canonical_leafSub_bounds (w := w) (base := base) h u).trans
        ((Nat.le_add_right _ _).trans (canonical_workTmpHdr_bounds h).1.le))
  refine ⟨h2w, fun hlt3 => ?_, fun hge3 => ?_⟩
  · dsimp only [leafSubBitOff] at hsub_fbo
    rw [ite_eq_left hlt3] at hsub_fbo
    fits
  · have h3 : 3 ≤ P.depth := Nat.le_of_not_lt hge3
    have hnn_lt : 2 ^ P.cumBranchBits P.depth < 2 ^ w :=
      ((P.numNodes_le_cap le_rfl).trans_eq (canonicalSchedule_cap h)).trans_lt (by omega)
    have hcb_w : tl.dl.cumBranchBitsDepth - tl.dfs.cumBranchBits3 < w :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp hnn_lt)
    have hnode_le_w : tl.wl.idSeedBitsDepth + tl.mmRep.subBits ≤ w := by
      have h_tot := canonical_sub3TotalBits_add_idBits3_le h h3
      have hL_le : Nat.log 2 n ≤ w := (Nat.log_lt_of_lt_pow (by omega) (by omega)).le
      have hrel := sub3RelOff_add_level_le_total P (leafSubBitsOf P) h3 le_rfl
      have h1m := Nat.mul_le_mul_right (sub3NodeBits P (leafSubBitsOf P) P.depth)
        (numNodes_div_eq_two_pow_cumBranchFrom P h3 ▸ Nat.one_le_two_pow :
          1 ≤ P.numNodes P.depth / P.numNodes 3)
      have hsn : sub3NodeBits P (leafSubBitsOf P) P.depth =
          tl.wl.idSeedBitsDepth + tl.mmRep.subBits := by
        simp only [sub3NodeBits, TreeSchedule.nodeHashSeedBits, tl, canonicalTreeLayout,
          canonicalMinimapReplaceLayout, P, ite_eq_right (by omega : P.depth ≠ 0),
          ite_eq_right (Nat.lt_irrefl _), Nat.zero_add]
      rw [one_mul, hsn] at h1m
      rw [hsn] at hrel
      dsimp only [P] at h1m hrel
      omega
    dsimp only [leafSubBitOff] at hsub_fbo
    rw [ite_eq_right hge3] at hsub_fbo
    exact ⟨P.cumBranchBits_mono h3, hcb_w, hnode_le_w.trans_lt Nat.lt_two_pow_self,
      hsub_fbo.trans_lt hfit_fbo⟩

/-- Canonical split-leaf header width, pre-forest offset bounds (for `leafSubBitOff`,
`leafSpillHdrBitOff`, and the `powK` table prefix), and `LeafSubBitOffPre` for leaf `u` and any
memory state `s` under `U ≤ 2 ^ w`. -/
theorem canonical_leaf_stage_bounds {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    (s : Memory.State)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    tl.dl.leafSpillHdrBits ≤ w ∧
    leafSubBitOff tl.leafStageEnv u.val + tl.mmRep.subBits < forestBitOffOf P ∧
    leafSpillHdrBitOff tl.leafStageEnv u.val + tl.dl.leafSpillHdrBits < forestBitOffOf P ∧
    tl.mm.mmTabBitOff + (tl.mm.nLeaf + 1) * tl.mm.hdrBits < forestBitOffOf P ∧
    LeafSubBitOffPre w (tl.leafStageEnv, u.val) s := by
  intro P tl
  have h1d : P.depth ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide) P.two_le_depth)
  have hcu_pos : 1 ≤ leafChooseUn P := Nat.choose_pos (by
    dsimp only [leafN, leafU, TreeSchedule.nLow]
    rw [ite_eq_right h1d]
    exact (Nat.sub_le _ _).trans ((Nat.le_add_right _ _).trans
      (P.nHigh_le_two_pow_idBits P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl)))
  have hsp_le : leafSpillHdrBitsOf P ≤ leafHdrBits P :=
    max_le_max le_rfl (Nat.clog_mono_right _ (Nat.le_mul_of_pos_left _ hcu_pos))
  obtain ⟨_, _, hsp_wth⟩ := leaf_hdr_bounds (w := w) (base := base) h u
  have htab_wth : tl.mm.mmTabBitOff + (tl.mm.nLeaf + 1) * tl.mm.hdrBits ≤ workTmpHdrOffOf P := by
    dsimp only [tl, canonicalTreeLayout, canonicalMinimapEnv, canonicalMinimapReplaceLayout,
      workTmpHdrOffOf, leafSpillHdrBaseOffOf, leafSub2BaseOffOf, sub3BaseOffOf, metaRegionOffOf,
      waitRegionOffOf, altSeedRegionOffOf, seedRegionOffOf, dfsTabOffOf, dfsScratchOffOf,
      descBaseOffOf, mmBufOffOf, mmActOffOf, elemTabOffOf, chooseTabOffOf, mmTablesEndOff,
      mmRelocOff, mmTransMetaOff, mmLookupEndOff, mmSubTabOff, P]
    omega
  have hwth_lt : workTmpHdrOffOf P < forestBitOffOf P :=
    (Nat.le_add_right _ _).trans_lt (canonical_workTmpHdr_bounds h).1
  exact ⟨hsp_le.trans (canonicalMinimapEnv_valid h hU tl.mm.streamBase).hdrBits_le_w,
    (canonical_leafSub_bounds (w := w) (base := base) h u).trans_lt hwth_lt,
    hsp_wth.trans_lt hwth_lt, htab_wth.trans_lt hwth_lt,
    canonical_leaf_sub_pre h hU s u⟩

/-- Reusable canonical specification for `Layout.stageLeafHdrGenProg (tl.leafStageEnv, u.val)`,
establishing `LeafMinimapRep` at
`⟨tl.wl.workTmpHdrOff, leafSlotsBitOff tl.leafStageEnv tl.sp.memBits u.val⟩` while preserving
`TreeMemRep` and `rootForestPot`. -/
theorem stageLeaf_canonical_spec {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s) (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let prog := stageLeafHdrGenProg (tl.leafStageEnv, u.val)
    let s' := (Memory.spec 0).clientState s prog
    StageLeafHdrPre w (tl.leafStageEnv, u.val) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 10 ∧ s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
    TreeMemRep h w base scheme st padCard s'.mem ∧
    LeafMinimapRep tl.mm tl.sp.memBits (P.quotUniv P.depth * P.valBound) scheme
      ⟨tl.wl.workTmpHdrOff, leafSlotsBitOff tl.leafStageEnv tl.sp.memBits u.val⟩
      (st.leaves u).toFixedEncoded s'.mem ∧
    rootForestPot tl.fe s'.mem = rootForestPot tl.fe s.mem ∧
    (∀ a, a < base → s'.mem a = s.mem a) := by
  intro P tl prog s'
  have hrdy := canonical_seedEvalReady_forest h hU hfr hrep.clmulRep
  have hw_pos : 0 < w := lt_of_le_of_lt (Nat.zero_le _) hrdy.h2bTri_lt
  have hwth_fbo : tl.wl.workTmpHdrOff + tl.mm.hdrBits < forestBitOffOf P :=
    (canonical_workTmpHdr_bounds h).1
  obtain ⟨hsp_w, hsub_end, hsp_end, htab_end, hl_pre⟩ :=
    canonical_leaf_stage_bounds (base := base) h hU s u
  have hpre : StageLeafHdrPre w (tl.leafStageEnv, u.val) s :=
    ⟨forestBitOffOf P, rfl,
      (canonicalMinimapReplaceLayout_valid h hU tl.mm.streamBase).subBits_le_w,
      hsp_w, hrep.mmTabRep.hdrBits_le_w, hl_pre, hsub_end, hsp_end, htab_end, hwth_fbo, by
        have hsp : readBitsAt tl.mm.streamBase (leafSpillHdrBitOff tl.leafStageEnv u.val)
            tl.dl.leafSpillHdrBits w s.mem = _ := (hrep.leavesRep u).spill_eq
        have hsub : readBitsAt tl.mm.streamBase (leafSubBitOff tl.leafStageEnv u.val)
            tl.mmRep.subBits w s.mem = _ := (hrep.leavesRep u).sub_eq
        have hpk : readBitsAt tl.mm.streamBase (tl.mm.mmTabBitOff + tl.mm.nLeaf * tl.mm.hdrBits)
            tl.mm.hdrBits w s.mem = _ := hrep.mmTabRep.powK_eq tl.mm.nLeaf le_rfl
        dsimp only [TreeLayout.leafStageEnv] at hsp hsub ⊢
        rw [hsp, hsub, hpk, Nat.mod_add_div]
        exact ((st.leaves u).toFixedEncoded.header.isLt.trans_le
          hrep.mmTabRep.hdrUniv_le_pow).trans_le
          (Nat.pow_le_pow_right Nat.two_pos hrep.mmTabRep.hdrBits_le_w),
      hrdy.hfit_tb, hrdy.hfr_st⟩
  have hsub_bd := (Nat.le_add_right _ _).trans_lt hsub_end
  have hsp_bd := (Nat.le_add_right _ _).trans_lt hsp_end
  have htab_bd :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _).trans_lt htab_end
  have htmp_bd := (Nat.le_add_right _ _).trans_lt hwth_fbo
  have hdisj_slots : tl.wl.workTmpHdrOff + tl.mm.hdrBits ≤
      leafSlotsBitOff tl.leafStageEnv tl.sp.memBits u.val := by
    dsimp only [leafSlotsBitOff, TreeLayout.leafStageEnv, tl, canonicalTreeLayout,
      leafSlotsBaseOffOf, payloadBaseOffOf, P] at hwth_fbo ⊢
    omega
  obtain ⟨hvh, hcost, hmod, hfr', hleaf_mm, hread_disj⟩ := framedTriple_iff_realization.mp
    (stageLeafHdrGenProg_splitToMinimap_framedTriple (w := w) (totalBits := forestBitOffOf P) rfl
      hwf hrep.mmTabRep (hrep.leavesRep u) hsub_bd hsp_bd htab_bd htmp_bd (Or.inl hdisj_slots)
      hrdy.hfr_st)
  have hwf' : Memory.WellFormed w s' := by
    rw [show s' = _ from clientState_stageLeafHdrGenProg tl.leafStageEnv u.val s]
    exact hwf.writeBitsAt hrep.mmTabRep.hdrBits_le_w _
  have hbelow : ∀ a, a < tl.mm.streamBase → s'.mem a = s.mem a := fun a ha =>
    hmod.2 a (ha.trans_le ((Nat.le_add_right _ _).trans hrdy.hfr_st)) fun hc =>
      (Nat.not_le.mpr ha) (Set.mem_Ico.mp hc).1
  have hrf := rootOff_le tl.fe
  exact ⟨hpre, hvh, hcost, hfr', hwf',
    congrTreeMemRep_nonwork hU hrep (hrep.clmulRep.congr hw_pos fun a _ ha2 => hbelow a ha2)
      (fun _ _ hhi => hread_disj _ _ (Or.inl hhi))
      (fun _ _ hlo _ => hread_disj _ _ (Or.inr (hwth_fbo.le.trans hlo))),
    hleaf_mm,
    rootForestPot_eq_of_hdr_dir
      (fun _ _ hlo _ => hread_disj _ _ (Or.inr (hwth_fbo.le.trans hlo)))
      (fun _ _ hlo _ => hread_disj _ _ (Or.inr (hwth_fbo.le.trans
        (hrf.1.trans (hrf.2.1.trans (hrf.2.2.1.trans (hrf.2.2.2.1.trans hlo))))))),
    fun a ha => hbelow a (ha.trans_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))⟩

/-! ## Section 4: Closed Non-Vacuity Check -/

private theorem witnessBase_23 : 23 ≤ thresholdLogN 1 1 :=
  (by decide : 23 ≤ 2 ^ 5).trans ((Nat.pow_le_pow_right Nat.two_pos (by decide : 5 ≤ 250)).trans
    ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos 50)).trans (two_pow_300_le_thresholdLogN 1 1)))

private def witnessLogN : ℕ := 2 ^ thresholdN 1 1

private theorem witnessRegime :
    ValidRegime (2 ^ (2 * witnessLogN)) 2 (2 ^ witnessLogN) (2 ^ witnessLogN) 1 1 1 1 := by
  have hlog : thresholdLogN 1 1 ≤ witnessLogN :=
    ((Nat.lt_two_pow_self (n := thresholdLogN 1 1)).le.trans_eq
      (thresholdN_eq 1 1).symm).trans Nat.lt_two_pow_self.le
  have hU : (2 ^ witnessLogN) ^ (1 + 1) = (2 ^ (2 * witnessLogN)) ^ 1 := by
    rw [show 1 + 1 = 2 from rfl, ← Nat.pow_mul, Nat.mul_comm witnessLogN 2, pow_one]
  refine ⟨le_rfl, le_rfl, le_rfl, by decide, Nat.pow_le_pow_right Nat.two_pos hlog,
    hU.le, hU.symm.le, Nat.two_pow_pos _, le_rfl, ?_⟩
  rw [Nat.log_pow Nat.one_lt_two]
  exact Nat.le_mul_of_pos_right _ Nat.one_le_two_pow

private theorem witnessBaseRegime :
    ValidRegime (thresholdN 1 1 ^ 2) 2 (thresholdN 1 1) (thresholdN 1 1) 1 1 1 1 :=
  ⟨le_rfl, le_rfl, le_rfl, by decide, le_rfl, by rw [pow_one], by rw [pow_one],
    (thresholdN_eq 1 1).symm ▸ Nat.two_pow_pos _, le_rfl, by
      rw [thresholdN_eq, Nat.log_pow Nat.one_lt_two]
      exact Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le (by decide) witnessBase_23)⟩

private theorem witnessRegime_depth : 4 ≤ (canonicalSchedule witnessRegime).depth := by
  have h23 := witnessBase_23
  have hlog2 : Nat.log 2 (Nat.log 2 (thresholdN 1 1)) = Nat.log 2 (thresholdLogN 1 1) := by
    rw [thresholdN_eq 1 1, Nat.log_pow Nat.one_lt_two]
  have ht300 : 300 ≤ Nat.log 2 (thresholdLogN 1 1) :=
    witnessBaseRegime.three_hundred_le_log_log.trans_eq hlog2
  have h2ls : 2 ^ Nat.logStar (2 ^ witnessLogN) ≤ 128 * (Nat.log 2 (thresholdLogN 1 1) + 1) := by
    have hls1 : Nat.logStar (2 ^ witnessLogN) = Nat.logStar witnessLogN + 1 :=
      (Nat.logStar_of_two_le witnessRegime.two_le_n).trans
        (congrArg (· + 1) (congrArg Nat.logStar (Nat.clog_pow _ _ Nat.one_lt_two)))
    have hls2 : Nat.logStar witnessLogN = Nat.logStar (thresholdN 1 1) + 1 := by
      have hn0_pos : 1 ≤ thresholdN 1 1 := Nat.one_le_two_pow.trans_eq (thresholdN_eq 1 1).symm
      exact (Nat.logStar_of_two_le (Nat.pow_le_pow_right Nat.two_pos hn0_pos)).trans
        (congrArg (· + 1) (congrArg Nat.logStar (Nat.clog_pow _ _ Nat.one_lt_two)))
    have hb := witnessBaseRegime.two_pow_logStar_le_log_log
    rw [hls1, hls2, Nat.pow_add, Nat.pow_add]
    omega
  have htK : 2 ^ 11 * (Nat.log 2 (thresholdLogN 1 1) - 11) ≤ thresholdLogN 1 1 :=
    (Nat.mul_le_mul_left (2 ^ 11) Nat.lt_two_pow_self.le).trans
      ((Nat.pow_add 2 11 _).symm.le.trans
        ((Nat.pow_le_pow_right Nat.two_pos (by omega)).trans (Nat.pow_log_le_self 2 (by omega))))
  rw [show 2 ^ 11 = 2048 from by decide] at htK
  let M := max minRedundancyRatio (2 ^ Nat.logStar (2 ^ witnessLogN))
  let r := redundancyRatio (2 ^ witnessLogN) (2 ^ witnessLogN)
  have hM_pos : 0 < M := (Nat.two_pow_pos _).trans_le (le_max_right _ _)
  have hM_le : M ≤ 128 * (Nat.log 2 (thresholdLogN 1 1) + 1) := by
    dsimp only [M, minRedundancyRatio]
    omega
  have hM_le_n : M ≤ 2 ^ witnessLogN :=
    (by omega : M ≤ thresholdLogN 1 1).trans
      (((Nat.lt_two_pow_self (n := thresholdLogN 1 1)).le.trans_eq (thresholdN_eq 1 1).symm).trans
        ((Nat.lt_two_pow_self (n := thresholdN 1 1)).le.trans
          (Nat.lt_two_pow_self (n := witnessLogN)).le))
  have hdiv_pos : 1 ≤ (2 ^ witnessLogN) / M :=
    (Nat.le_div_iff_mul_le hM_pos).mpr ((one_mul M).symm ▸ hM_le_n)
  have hr_le : r ≤ 2 * M := by
    dsimp only [r, redundancyRatio, effRedundancy]
    rw [max_eq_right hdiv_pos, min_eq_right (Nat.div_le_self _ _), max_eq_left hdiv_pos]
    refine Nat.div_le_of_le_mul ((Nat.lt_mul_div_succ _ (b := M) hM_pos).le.trans ?_)
    have hmul := Nat.mul_le_mul_left M
      (by omega : (2 ^ witnessLogN) / M + 1 ≤ 2 * ((2 ^ witnessLogN) / M))
    rw [Nat.mul_left_comm M 2, ← Nat.mul_assoc, Nat.mul_comm (2 * M)] at hmul
    exact hmul
  have hit3 : Nat.iterLog 3 (2 ^ witnessLogN) = thresholdLogN 1 1 := by
    rw [Nat.iterLog_succ, Nat.iterLog_succ, Nat.iterLog_succ, Nat.iterLog_zero,
      Nat.log_pow Nat.one_lt_two, witnessLogN, Nat.log_pow Nat.one_lt_two,
      thresholdN_eq 1 1, Nat.log_pow Nat.one_lt_two]
  by_contra hlt
  rw [canonicalSchedule_depth] at hlt
  change ¬ 4 ≤ treeDepth (2 ^ (2 * witnessLogN)) r at hlt
  have hle := hit3.symm.le.trans ((Nat.iterLog_mono 3 (Nat.pow_le_pow_right Nat.two_pos
    (Nat.le_mul_of_pos_left witnessLogN Nat.two_pos))).trans ((Nat.iterLog_anti_left _
    (by omega : treeDepth (2 ^ (2 * witnessLogN)) r ≤ 3)).trans
    (iterLog_treeDepth_le witnessRegime.one_le_redundancyRatio)))
  dsimp only [r] at hr_le
  omega

/-- Closed existence witness of a `ValidRegime` with `U = 2 ^ (2 * L)`, `V = 2`, and
`n = R = 2 ^ L` (`1 ≤ L`) whose canonical schedule satisfies `4 ≤ depth`, for non-vacuity checks
over inner levels `3 ≤ ℓ < depth`. -/
theorem exists_validRegime_four_le_depth :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1),
      1 ≤ L ∧ 4 ≤ (canonicalSchedule h).depth :=
  ⟨witnessLogN, witnessRegime, Nat.one_le_two_pow, witnessRegime_depth⟩

/-- Closed existence witness of a `ValidRegime` with `U = 2 ^ (2 * L)`, `V = 2`, and
`n = R = 2 ^ L` whose canonical schedule satisfies `3 ≤ depth`, for non-vacuity checks over inner
levels `2 ≤ ℓ < depth`. -/
theorem exists_validRegime_three_le_depth :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1),
      3 ≤ (canonicalSchedule h).depth :=
  let ⟨L, h, _, hd⟩ := exists_validRegime_four_le_depth
  ⟨L, h, Nat.le_of_succ_le hd⟩

/-- Closed non-vacuity check instantiating `buildNodeInnerEnv_canonical_spec`,
`buildNodeWaitEnv_canonical_spec`, and `stageLeaf_canonical_spec` under `TreeMemRep`. -/
private example :
    ∃ (U V n R w base : ℕ) (h : ValidRegime U V n R 1 1 1 1),
      U ≤ 2 ^ w ∧ V ≤ 2 ^ w ∧ 3 ≤ (canonicalSchedule h).depth ∧
      ∀ scheme st padCard s,
        base + totalSpaceWords h w ≤ s.frontier → Memory.WellFormed w s →
        TreeMemRep h w base scheme st padCard s.mem →
        let tl := canonicalTreeLayout h w base
        BuildNodeInnerEnvPre w ((innerParamsOf tl, 2), 0) s ∧
        BuildNodeWaitEnvPre w ((waitParamsOf tl, 2), 0) s ∧
        StageLeafHdrPre w (tl.leafStageEnv, 0) s := by
  have hU_le := Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ (2 * witnessLogN))
  have hV_le : 2 ≤ 2 ^ (2 * witnessLogN + 1) :=
    (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right Nat.two_pos (Nat.le_add_left 1 _))
  have hd3 : 3 ≤ (canonicalSchedule witnessRegime).depth := Nat.le_of_succ_le witnessRegime_depth
  refine ⟨2 ^ (2 * witnessLogN), 2, 2 ^ witnessLogN, 2 ^ witnessLogN, 2 * witnessLogN + 1, 0,
    witnessRegime, hU_le, hV_le, hd3, fun scheme st padCard s hfr hwf hrep =>
    ⟨(buildNodeInnerEnv_canonical_spec hU_le hV_le hfr hrep le_rfl hd3
        ⟨0, (canonicalSchedule witnessRegime).numNodes_pos 2⟩).1,
      (buildNodeWaitEnv_canonical_spec hU_le hfr hrep le_rfl
        (canonicalSchedule witnessRegime).two_le_depth
        ⟨0, (canonicalSchedule witnessRegime).numNodes_pos 2⟩).1,
      (stageLeaf_canonical_spec hU_le hfr hwf hrep
        ⟨0, (canonicalSchedule witnessRegime).numNodes_pos _⟩).1⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops

end
