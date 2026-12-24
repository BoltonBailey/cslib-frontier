/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.RouteZeroProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready

/-!
# Canonical Level `0 → 1` Routing Specifications on `TreeLayout` and `TreeMemRep`

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.1 and Section 5.6). Connects the `Ops.RouteZeroProg` Word-RAM programs to the canonical
`TreeLayout` and `TreeMemRep` invariants (`Ops.Ready`, `Ops.Frame`):

1. **Canonical seed bounds (`canonical_seedBound`)**: proves that every per-node hash seed slice
   `[off, off + nodeHashSeedBits ℓ)` fits inside `workTmpHdrOffOf P` (`≤ layoutTotalBits h` and
   `< U`) across `ValidRegime`.
2. **Layout projections and canonical parameter builder (`descEnvOf`, `routeZeroEnvOf`,
   `buildPrimZeroOne_canonical_spec`)**: extracts `DescLookupEnv` and `RouteZeroEnv` from
   `TreeLayout` and proves `BuildZeroOneStepPre` and `Memory.FramedTriple` (`cost ≤ 96`, frame `∅`)
   recovering `mkPrimZeroOneParams` under `U ≤ 2 ^ w` (without requiring `V ≤ 2 ^ w`).
3. **Top-level key routing (`routeKeyToCoordOne_spec`)**: proves `RouteKeyToCoordOnePre` and
   `Memory.FramedTriple` for `routeKeyToCoordOneGenProg` (`cost ≤ 96 + routerRoundCostBound P 0
   P.cap + idCompressorCostBound P 1 P.cap`), mapping `(tag, idx)` to `st.seeds.levelCoordEquiv 1`
   under strict `Fits w U` (`U < 2 ^ w`, without requiring `V ≤ 2 ^ w`) while modifying only the
   scratch buffer `Set.Ico base (base + scratchWords P w)` and preserving `TreeMemRep` and
   `rootForestPot`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.descEnvOf`,
  `routeZeroEnvOf`: projections from `TreeLayout` to `DescLookupEnv` and `RouteZeroEnv`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.canonical_seedBound`:
  canonical per-node hash seed bounds inside `workTmpHdrOffOf`, `layoutTotalBits`, and `U`.
* `canonical_descBase_le`, `canonical_scratchSafe_sub`: canonical descriptor-table end bound inside
  `forestBitOffOf` and trinomial scratch containment inside
  `Set.Ico base (base + scratchWords P w)`.
* `buildPrimZeroOne_raw_spec`, `buildPrimZeroOne_canonical_spec`: canonical recovery of
  `mkPrimZeroOneParams` from `LevelDescTableRep` and from `TreeMemRep`.
* `routeKeyToCoordOne_spec`: framed canonical refinement for `routeKeyToCoordOneGenProg`,
  preserving `TreeMemRep` and `rootForestPot`.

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
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.StepCoordProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg

/-! ## Section 1: Canonical Seed Bounds and `TreeLayout` Projections -/

private theorem workTmpHdrOff_le_forestBitOff (P : TreeSchedule) :
    workTmpHdrOffOf P ≤ forestBitOffOf P :=
  (Nat.le_add_right _ _).trans (workTmpHdrOffOf_add_leafHdrBits_lt_forestBitOffOf P).le

/-- Canonical per-node hash seed slice bound inside `workTmpHdrOffOf P` (`≤ layoutTotalBits h`
and `< U`). -/
theorem canonical_seedBound {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {ℓ : ℕ} (hℓ : ℓ ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ)) :
    let P := canonicalSchedule h
    let off := seedBaseOffOf P ℓ + u.val * P.nodeHashSeedBits ℓ
    off + P.nodeHashSeedBits ℓ ≤ workTmpHdrOffOf P ∧
    off + P.nodeHashSeedBits ℓ ≤ layoutTotalBits h ∧
    off + P.nodeHashSeedBits ℓ < U := by
  intro P off
  have h1 := (seedBaseOffOf_add_nodeHashSeedBits_le P hℓ u.isLt).1
  have r := canonical_region_order h
  have h3 : altSeedRegionOffOf P ≤ workTmpHdrOffOf P :=
    r.alt_w.trans (r.w_m.trans (r.m_s3.trans (r.s3_l2.trans (r.l2_lsh.trans r.lsh_lt_wth.le))))
  have hw_fbo := workTmpHdrOff_le_forestBitOff P
  have hfbo_tb : forestBitOffOf P ≤ layoutTotalBits h := (forestBitOff_lt_layoutTotalBits h).le
  have hfbo_lt := (forestBitOff_slack_and_lt h).2.2
  have hoff_wth : off + P.nodeHashSeedBits ℓ ≤ workTmpHdrOffOf P := h1.trans h3
  exact ⟨hoff_wth, (hoff_wth.trans hw_fbo).trans hfbo_tb,
    (hoff_wth.trans hw_fbo).trans_lt hfbo_lt⟩

/-- Project the `9`-word `DescLookupEnv` from `tl : TreeLayout`. -/
@[expose] def descEnvOf (tl : TreeLayout) : DescLookupEnv :=
  ⟨tl.dfs.sc, tl.dfs.descBaseOff, tl.dfs.descFieldBits⟩

/-- Project the `11`-word `RouteZeroEnv` from `tl : TreeLayout`. -/
@[expose] def routeZeroEnvOf (tl : TreeLayout) : RouteZeroEnv :=
  ⟨tl.dl.univ, tl.dl.branchBits0, descEnvOf tl⟩

/-! ## Section 2: Canonical Level-`0 ↔ 1` Recovery (`buildPrimZeroOne_canonical_spec`) -/

/-- The canonical level-descriptor table fits inside the pre-forest prefix `forestBitOffOf P`. -/
theorem canonical_descBase_le {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    descBaseOffOf P + (P.depth + 1) * (24 * descFieldBits P) ≤ forestBitOffOf P := by
  refine le_trans ?_ (workTmpHdrOff_le_forestBitOff (canonicalSchedule h))
  dsimp only [workTmpHdrOffOf, leafSpillHdrBaseOffOf, leafSub2BaseOffOf, sub3BaseOffOf,
    metaRegionOffOf, waitRegionOffOf, altSeedRegionOffOf, seedRegionOffOf, dfsTabOffOf,
    dfsScratchOffOf]
  omega

/-- `TreeMemRep`-free canonical `buildPrimZeroOneGenProg` specification over
`canonicalTreeLayout h w base`: proves `BuildZeroOneStepPre` and `Memory.FramedTriple` (`cost ≤ 96`,
frame `∅`) producing `mkPrimZeroOneParams`, under `U ≤ 2 ^ w`, frontier fit, and
`LevelDescTableRep`. -/
theorem buildPrimZeroOne_raw_spec
    {U V n R p_min q_min p_max q_max w base : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hdesc : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w (canonicalSchedule h).cap s.mem) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let de := descEnvOf tl
    BuildZeroOneStepPre w de s ∧
    Memory.FramedTriple w s (buildPrimZeroOneGenProg de) 96 ∅ fun p0 t =>
      p0 = mkPrimZeroOneParams P w tl.mm.streamBase
        (seedBaseOffOf P 0) (seedBaseOffOf P 1) (P.nodeHashSeedBits 1)
        tl.dfs.sc.clmulBase base P.cap ∧
      t = s := by
  intro P tl de
  obtain ⟨_, _, hfbo_lt⟩ := forestBitOff_slack_and_lt h
  have hfr_fbo : tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w ≤ s.frontier :=
    ((Nat.add_le_add_left (packedWords_mono (forestBitOff_lt_layoutTotalBits h).le le_rfl)
      _).trans_eq (canonical_streamBase_add_eq (w := w) (base := base) h)).trans hfr
  have h0d : 0 < P.depth := Nat.lt_of_lt_of_le (by decide) P.two_le_depth
  have hany_of : P.usesDoubleTabRouter 0 →
      ((Finset.range P.depth).filter fun ℓ => P.usesDoubleTabRouter ℓ).Nonempty := fun hdt =>
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h0d, hdt⟩⟩
  have hfb_w : descFieldBits P ≤ w := show Nat.clog 2 (canonicalSchedule h).univ ≤ w from
    (canonicalSchedule_univ h).symm ▸ Nat.clog_le_of_le_pow hU
  have hrd_pre : ∀ ℓ ≤ P.depth, LevelDescAccessPre w
      ⟨de.sc.streamBase, de.descBaseOff, de.descFieldBits, de.sc.w, ℓ⟩ s := fun ℓ hℓ =>
    have hbd_ℓ := (Nat.add_le_add_left (Nat.mul_le_mul_right (24 * descFieldBits P)
      (Nat.add_le_add_right hℓ 1)) (descBaseOffOf P)).trans (canonical_descBase_le h)
    ⟨_, rfl, hdesc.fieldBits_pos, hfb_w, hbd_ℓ, hbd_ℓ.trans_lt (hfbo_lt.trans_le hU), hfr_fbo⟩
  have h1w : 1 < w := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
    ((show 2 ^ 1 < 2 * n from Nat.mul_lt_mul_of_pos_left h.two_le_n Nat.two_pos).trans_le
      (h.two_mul_n_le_univ.trans hU))
  have hsc_eq : de.sc = mkCanonicalScalars P w tl.mm.streamBase tl.dfs.sc.clmulBase base P.cap :=
    rfl
  have hbs_pre : BuildStepCoordPre w
      ⟨de.sc, (mkCanonicalLevelDesc P (canonicalLayoutOffsets P) P.cap 0).toStepParent,
        (mkCanonicalLevelDesc P (canonicalLayoutOffsets P) P.cap 1).toStepChild,
        seedBaseOffOf P 0, P.nodeHashSeedBits 0, seedBaseOffOf P 1, P.nodeHashSeedBits 1⟩ s := by
    refine ⟨h1w, fun hu1 => ?_⟩
    rw [hsc_eq] at hu1 ⊢
    dsimp only [mkCanonicalScalars, mkCanonicalLevelDesc, LevelDesc.toStepParent] at hu1 ⊢
    by_cases hdt : P.usesDoubleTabRouter 0
    · obtain ⟨hc1, _, hcb_le, _⟩ := DfsCoordSpec.routerSeedBits_dt_bounds P hdt
      have hnh := (canonical_seedBound h (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩).2.2
      dsimp only [TreeSchedule.nodeHashSeedBits] at hnh
      rw [ite_eq_left rfl] at hnh
      have hfit_rc : Fits w (2 * FeistelPerm.childRouterRep P.epsInv P.alphaInv *
          FeistelPerm.childRouterChars P.epsInv) :=
        (((((Nat.le_mul_of_pos_left _ hc1).trans (Nat.le_mul_of_pos_right _
          (Nat.two_pow_pos _))).trans hcb_le).trans (Nat.le_add_left _ _)).trans_lt hnh).trans_le hU
      simp only [hany_of hdt, ↓reduceIte]
      exact ⟨hfit_rc.of_le (Nat.le_mul_of_pos_right _ hc1), hfit_rc⟩
    · rw [decide_eq_false (fun h0 => hdt h0.2)] at hu1
      simp only [Bool.false_eq_true, ↓reduceIte, zero_ne_one] at hu1
  have hd0 : readLevelDescPure ⟨de.sc.streamBase, de.descBaseOff, de.descFieldBits, de.sc.w, 0⟩
      s.mem = mkCanonicalLevelDesc P (canonicalLayoutOffsets P) P.cap 0 := hdesc 0 (Nat.zero_le _)
  have hd1 : readLevelDescPure ⟨de.sc.streamBase, de.descBaseOff, de.descFieldBits, de.sc.w, 1⟩
      s.mem = mkCanonicalLevelDesc P (canonicalLayoutOffsets P) P.cap 1 :=
    hdesc 1 (Nat.one_le_of_lt P.two_le_depth)
  have hpre : BuildZeroOneStepPre w de s :=
    ⟨hrd_pre 0 (Nat.zero_le _), hrd_pre 1 (Nat.one_le_of_lt P.two_le_depth), by
      rw [hd0, hd1]
      exact hbs_pre⟩
  refine ⟨hpre, (buildPrimZeroOne_framedTriple hpre).mono le_rfl fun p0 t ⟨hp0, ht⟩ => ⟨?_, ht⟩⟩
  rw [hp0, hd0, hd1, clientResult_buildStepCoordGenProg, hsc_eq]
  unfold mkPrimZeroOneParams mkRouterEvalParams mkIdTriParams setRouterBitOff
  dsimp only [mkCanonicalScalars, mkCanonicalLevelDesc, canonicalLayoutOffsets,
    LevelDesc.toStepParent, LevelDesc.toStepChild]
  by_cases hdt : P.usesDoubleTabRouter 0
  · simp only [h0d, hdt, and_self, decide_true, ↓reduceIte, hany_of hdt, Nat.le_refl]
  · simp only [h0d, hdt, and_false, decide_false, Bool.false_eq_true, ↓reduceIte,
      zero_ne_one, Nat.le_refl]

/-- Canonical `buildPrimZeroOneGenProg` specification over `canonicalTreeLayout h w base`: proves
`BuildZeroOneStepPre` and `Memory.FramedTriple` (`cost ≤ 96`, frame `∅`) producing
`mkPrimZeroOneParams`, under `U ≤ 2 ^ w`, frontier fit, and `TreeMemRep`. -/
theorem buildPrimZeroOne_canonical_spec
    {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hrep : TreeMemRep h w base scheme st padCard s.mem) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let de := descEnvOf tl
    BuildZeroOneStepPre w de s ∧
    Memory.FramedTriple w s (buildPrimZeroOneGenProg de) 96 ∅ fun p0 t =>
      p0 = mkPrimZeroOneParams P w tl.mm.streamBase
        (seedBaseOffOf P 0) (seedBaseOffOf P 1) (P.nodeHashSeedBits 1)
        tl.dfs.sc.clmulBase base P.cap ∧
      t = s :=
  buildPrimZeroOne_raw_spec hU hfr hrep.descRep

/-! ## Section 3: Canonical Top-Level Routing (`routeKeyToCoordOne_spec`) -/

private theorem canonical_routeZero_inputs_ok
    {U V n R p_min q_min p_max q_max w base tag idx : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hfitU : Fits w U)
    (hbr : (canonicalSchedule h).branchBits 0 < w)
    {x : Fin (canonicalSchedule h).paddedUniv}
    (hx_key : (tag = 0 ∧ idx < U ∧ x.val = idx) ∨
      (tag = 1 ∧ idx < n ∧ x.val = U + idx))
    {u₀ : Fin ((canonicalSchedule h).numNodes 0)}
    {lo₀ : Fin (2 ^ (canonicalSchedule h).branchBits 0)}
    {hi₀ : Fin ((canonicalSchedule h).routerRightUniv 0)}
    (hp0 : (canonicalSchedule h).paddedToPrimZeroEquiv x = (u₀, (lo₀, hi₀))) :
    let tl := canonicalTreeLayout h w base
    paddedSplitZero tl.dl.univ tl.dl.branchBits0 tag idx = (lo₀.val, hi₀.val) ∧
    (∀ s : Memory.State,
      PaddedSplitZeroPre w ((tl.dl.univ, tl.dl.branchBits0), (tag, idx)) s) ∧
    Fits w hi₀.val := by
  intro tl
  obtain ⟨hp0_1, hp0_2⟩ := (canonicalSchedule h).paddedToPrimZeroEquiv_snd x hp0
  have h2B_lt : 2 * 2 ^ (canonicalSchedule h).branchBits 0 ≤ 2 ^ w := by
    rw [Nat.mul_comm, ← Nat.pow_succ]
    exact Nat.pow_le_pow_right Nat.two_pos hbr
  have hR0_lt : (canonicalSchedule h).routerRightUniv 0 < U :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide))
      (two_mul_routerRightUniv_zero_lt_univ h)
  have hr_fit : Fits w hi₀.val := hi₀.isLt.trans (Nat.lt_of_lt_of_le hR0_lt hfitU.le)
  dsimp only [tl, canonicalTreeLayout, PaddedSplitZeroPre]
  rw [canonicalSchedule_univ h]
  rcases hx_key with ⟨rfl, hidx, hx_eq⟩ | ⟨rfl, hidx, hx_eq⟩
  · refine ⟨?_, fun _ => ⟨hfitU, hfitU.of_le hidx.le, h2B_lt, fun hn => absurd rfl hn⟩, hr_fit⟩
    rw [hp0_1, hp0_2, hx_eq]
    exact paddedSplitZero_real_eq U _ idx
  · have h2nU := h.two_mul_n_le_univ
    refine ⟨?_, fun _ => ⟨hfitU, hfitU.of_le (by omega), h2B_lt, fun _ => ?_⟩, hr_fit⟩
    · rw [hp0_1, hp0_2, hx_eq]
      exact paddedSplitZero_sentinel_eq U _ idx
    · rw [← hx_eq, ← hp0_2]
      exact hr_fit

/-- Any canonical `ScratchSafeAt` trinomial scratch interval rooted at `base` lies inside
`Set.Ico base (base + scratchWords P w)`. -/
theorem canonical_scratchSafe_sub {U V n R p_min q_min p_max q_max w base L₀ cEff : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s : Memory.State} {tp : TrinomialEvalParams}
    (htp : triScratchSet w tp = Set.Ico base (base + packedWords (6 * L₀) cEff w))
    (hsafe : ScratchSafeAt w (forestBitOffOf (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase
      (canonicalTreeLayout h w base).dfs.sc.clmulBase base
      (ClmulTabProg.clmulChunkBits (canonicalSchedule h).cap) L₀ cEff s) :
    triScratchSet w tp ⊆ Set.Ico base (base + scratchWords (canonicalSchedule h) w) := by
  obtain ⟨_, _, hdisj_cs, _⟩ := hsafe
  dsimp only [canonicalTreeLayout, canonicalMinimapEnv, DfsProbe.mkCanonicalDfsEnv,
    mkCanonicalScalars] at hdisj_cs
  have hsc_pos : 0 < scratchWords (canonicalSchedule h) w := by
    dsimp only [scratchWords, packedWords]
    exact Nat.add_pos_right _ (by decide)
  rw [htp]
  exact fun _ ⟨ha1, ha2⟩ => ⟨ha1, by omega⟩

/-- Canonical `Memory.FramedTriple` specification for `routeKeyToCoordOneGenProg`: routes
`(tag, idx)` (`tag = 0` for real key `u : Fin U`, `tag = 1` for sentinel key `i : Fin n`) to
`st.seeds.levelCoordEquiv 1` in `cost ≤ 96 + routerRoundCostBound P 0 P.cap +
idCompressorCostBound P 1 P.cap` under strict `Fits w U` (`U < 2 ^ w`, without requiring
`V ≤ 2 ^ w`), modifying only the scratch buffer `Set.Ico base (base + scratchWords P w)` and
preserving `TreeMemRep` and `rootForestPot`. -/
theorem routeKeyToCoordOne_spec
    {U V n R p_min q_min p_max q_max w base padCard tag idx : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hfitU : Fits w U)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (x : Fin (canonicalSchedule h).paddedUniv)
    (hx_key : (tag = 0 ∧ idx < U ∧ x.val = idx) ∨
      (tag = 1 ∧ idx < n ∧ x.val = U + idx)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let prog := routeKeyToCoordOneGenProg (routeZeroEnvOf tl, (tag, idx))
    let c₁ := st.seeds.levelCoordEquiv 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) x
    let S := Set.Ico base (base + scratchWords P w)
    RouteKeyToCoordOnePre w (routeZeroEnvOf tl, (tag, idx)) s ∧
    Memory.FramedTriple w s prog
      (96 + (routerRoundCostBound P 0 P.cap + idCompressorCostBound P 1 P.cap)) S
      fun res s' =>
        res = ⟨c₁.node.val, c₁.id.val, c₁.quot.val⟩ ∧
        s'.frontier = s.frontier ∧
        Memory.WellFormed w s' ∧
        TreeMemRep h w base scheme st padCard s'.mem ∧
        rootForestPot tl.fe s'.mem = rootForestPot tl.fe s.mem := by
  intro P tl prog c₁ S
  have hrdy := canonical_seedEvalReady_forest h hfitU.le hfr hrep.clmulRep
  obtain ⟨hbp_pre, hbp_ft⟩ := buildPrimZeroOne_canonical_spec hfitU.le hfr hrep
  rcases hp0 : P.paddedToPrimZeroEquiv x with ⟨u₀, lo₀, hi₀⟩
  obtain ⟨hxy_eq, hps_pre, hr_fit⟩ := canonical_routeZero_inputs_ok h hfitU
    (hrdy.branchBits_lt (Nat.zero_lt_two.trans_le P.two_le_depth)) (base := base) hx_key hp0
  have hs0_bd : seedBaseOffOf P 0 + P.nodeHashSeedBits 0 ≤ forestBitOffOf P := by
    simpa only [Nat.zero_mul, Nat.add_zero] using (canonical_seedBound h (Nat.zero_le _)
      ⟨0, P.numNodes_pos 0⟩).1.trans (workTmpHdrOff_le_forestBitOff P)
  obtain ⟨hpz_pre, hpz_ft⟩ := primZeroToCoordOneProg_spec hrdy hwf hs0_bd
    (fun u => (canonical_seedBound h (Nat.one_le_of_lt P.two_le_depth) u).1.trans
      (workTmpHdrOff_le_forestBitOff P))
    hrep.topSeedRep (fun u => hrep.nodeSeedsRep 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) u)
    lo₀ hi₀ hr_fit
  have hc₁_eq : st.seeds.primOneToCoordOneEquiv (st.seeds.primZeroToOneEquiv
      (⟨0, P.numNodes_pos 0⟩, (lo₀, hi₀))) = c₁ := by
    dsimp only [c₁]
    rw [st.seeds.levelCoordEquiv_one, st.seeds.levelOneCoordEquiv_apply, hp0,
      Subsingleton.elim (⟨0, P.numNodes_pos 0⟩ : Fin (P.numNodes 0)) u₀]
  refine ⟨⟨hps_pre (s := s), hbp_pre, by
    dsimp only [routeZeroEnvOf]
    rw [(clientResult_width w (buildPrimZeroOneGenProg (descEnvOf tl)) s).symm.trans
      hbp_ft.post.1, hxy_eq]
    exact hpz_pre⟩, ?_⟩
  have hft_seed : Memory.FramedTriple w s prog
      (96 + (routerRoundCostBound P 0 P.cap + idCompressorCostBound P 1 P.cap)) S
      (SeedEvalPost P w (forestBitOffOf P) tl.mm.streamBase tl.dfs.sc.clmulBase base P.cap s
        ⟨c₁.node.val, c₁.id.val, c₁.quot.val⟩) := by
    dsimp only [prog, routeZeroEnvOf]
    rw [routeKeyToCoordOneGenProg_eq,
      ← Nat.zero_add (96 + (routerRoundCostBound P 0 P.cap + idCompressorCostBound P 1 P.cap))]
    refine Memory.FramedTriple.bind_same
      (c₂ := 96 + (routerRoundCostBound P 0 P.cap + idCompressorCostBound P 1 P.cap))
      (((paddedSplitZero_framedTriple w _ _ tag idx s).frame_mono
        (Set.empty_subset S)).mono le_rfl fun xy t₁ hxy => ?_)
    rw [hxy.1, hxy.2, hxy_eq]
    refine Memory.FramedTriple.bind_same
      (c₂ := routerRoundCostBound P 0 P.cap + idCompressorCostBound P 1 P.cap)
      ((hbp_ft.frame_mono (Set.empty_subset S)).mono le_rfl fun p0 t₂ hp0 => ?_)
    rw [hp0.1, hp0.2, ← hc₁_eq]
    refine hpz_ft.frame_mono (Set.union_subset (fun a ha => ?_)
      (canonical_scratchSafe_sub rfl
        (hrdy.hid_tri_ready 1 le_rfl (Nat.one_le_of_lt P.two_le_depth))))
    by_cases hdt0 : (canonicalSchedule h).usesDoubleTabRouter 0
    · dsimp only [RouterEvalProg.routerScratchSet, mkPrimZeroOneParams, mkRouterEvalParams] at ha
      exact False.elim ((congrArg (a ∈ ·) (ite_eq_left (ite_eq_left hdt0))).mp ha)
    · dsimp only [RouterEvalProg.routerScratchSet, mkPrimZeroOneParams, mkRouterEvalParams] at ha
      rw [ite_eq_right fun h1 => zero_ne_one ((ite_eq_right hdt0).symm.trans h1)] at ha
      exact canonical_scratchSafe_sub rfl
        (hrdy.hrouter_tri_ready 0 (Nat.zero_lt_two.trans_le P.two_le_depth) hdt0) ha
  obtain ⟨hr, hfr', hwf', hrdy', _, _⟩ := hft_seed.post
  obtain ⟨hrep', hpot'⟩ := congrTreeMemRep_stream
    (lt_of_le_of_lt (Nat.zero_le _) hrdy.h2bTri_lt) hfitU.le hrep hrdy'.htab
    fun a ha _ => hft_seed.mem_eq_of_frontier_eq hfr' a fun haS => by
      have ha2 := (Set.mem_Ico.mp haS).2
      dsimp only [P, tl, canonicalTreeLayout, canonicalMinimapEnv] at ha ha2
      omega
  exact Memory.framedTriple_iff.mpr ⟨hft_seed.validHistory, hft_seed.cost_le, hft_seed.modifies,
    hc₁_eq ▸ hr, hfr', hwf', hrep', hpot'⟩

/-! ## Section 4: Unconditional Non-Vacuity Witness -/

private example :
    ∃ (U V n R : ℕ) (h : ValidRegime U V n R 1 1 2 1),
      seedBaseOffOf (canonicalSchedule h) 0 +
        (canonicalSchedule h).nodeHashSeedBits 0 < U ∧
      (∀ base, (routeZeroEnvOf (canonicalTreeLayout h U base)).univ = U) := by
  let L := thresholdLogN 1 2
  have h4 := ValidRegime.four_le_thresholdLogN 1 2
  have hU_eq : (2 ^ L) ^ (1 + 1) = (2 ^ (2 * L)) ^ 1 := by
    rw [pow_one, ← Nat.pow_mul, Nat.mul_comm L 2]
  have hU_up : (2 ^ (2 * L)) ^ 1 ≤ (2 ^ L) ^ (1 + 2) := by
    rw [pow_one, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right Nat.two_pos (by omega)
  have hreg : ValidRegime (2 ^ (2 * L)) 1 (2 ^ L) (2 ^ L) 1 1 2 1 := by
    refine ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, hU_eq.le, hU_up,
      Nat.two_pow_pos _, le_rfl, ?_⟩
    rw [Nat.log_pow Nat.one_lt_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hsb := (canonical_seedBound hreg (Nat.zero_le _)
    ⟨0, (canonicalSchedule hreg).numNodes_pos 0⟩).2.2
  rw [Nat.zero_mul, Nat.add_zero] at hsb
  exact ⟨_, _, _, _, hreg, hsb, fun _ => canonicalSchedule_univ hreg⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops

end
