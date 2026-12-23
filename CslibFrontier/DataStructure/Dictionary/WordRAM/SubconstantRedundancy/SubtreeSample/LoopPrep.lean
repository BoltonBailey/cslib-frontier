/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSample
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.CompressLeaf
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.LoopEnv
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.RouteSlice
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize

/-!
# Runtime Environment Builders (`SubtreeSample.LoopPrep`)

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Section 5.5,
Algorithm 4, `arXiv:2310.20536v1`). Provides parameter-free (`¬ReadsWidth`) read-only `Memory.Prog`
builders assembling the runtime environments for leaf compression (`CompressLeafEnv`), inner and
leaf node-seed rejection sampling (`NodeSeedTrialInput`), and inner slice routing
(`RouteNodeSliceEnv`), paired with `Realizes .exact` certificates (`work = 0`) and canonical
`Memory.FramedTriple` specifications against `LevelDescTableRep`.

## Main definitions

* `RadixScratchBases`, `encRadixScratchBases`, `RouteSliceStepArgs`, `encRouteSliceStepArgs`,
  `NodeSeedStepArgs`, `encNodeSeedStepArgs`: register-encoded step arguments and word-aligned
  radix-sort scratch bases.
* `prepCompressLeafProg`, `PrepCompressLeafPre`: leaf-compression environment builder
  (`CompressLeafEnv`).
* `prepNodeSeedLeafProg`, `PrepNodeSeedLeafPre`: leaf node-seed trial environment builder
  (`NodeSeedTrialInput`, `isInner = 0`).
* `prepNodeSeedInnerProg`, `PrepNodeSeedInnerPre`: inner node-seed trial environment builder
  (`NodeSeedTrialInput`, `isInner = 1`).
* `prepRouteNodeSliceProg`, `PrepRouteNodeSlicePre`: inner slice-routing environment builder
  (`RouteNodeSliceEnv`).

## Main results

* `realizes_prepCompressLeaf`, `prepCompressLeaf_spec`: `Realizes .exact` certificate and canonical
  `LevelDescTableRep` specification (`cost ≤ 144`, read-only `∅`) for `prepCompressLeafProg`.
* `realizes_prepNodeSeedLeaf`, `prepNodeSeedLeaf_spec`: `Realizes .exact` certificate and canonical
  `LevelDescTableRep` specification (`cost ≤ 96`, read-only `∅`) for `prepNodeSeedLeafProg`.
* `realizes_prepNodeSeedInner`, `prepNodeSeedInner_spec`: `Realizes .exact` certificate and
  canonical `LevelDescTableRep` specification (`cost ≤ 144`, read-only `∅`) for
  `prepNodeSeedInnerProg`.
* `realizes_prepRouteNodeSlice`, `prepRouteNodeSlice_spec`: `Realizes .exact` certificate and
  canonical `LevelDescTableRep` specification (`cost ≤ 192`, read-only `∅`) for
  `prepRouteNodeSliceProg`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleCheck
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.StepCoordProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg

/-! ## Section 1: Argument Records and Register Encodings -/

/-- Word-aligned scratch array bases (`keysBase`, `tmpKeysBase`, `cntBase`) for key-only
(`valBits = 0`) LSD radix sorting inside `checkNodeSeedGenProg`. -/
structure RadixScratchBases where
  /-- Base word address of the primary key array. -/
  keysBase : ℕ
  /-- Base word address of the temporary key array. -/
  tmpKeysBase : ℕ
  /-- Base word address of the histogram bucket-count array. -/
  cntBase : ℕ
  deriving DecidableEq

/-- Faithful `3`-word register encoding of `RadixScratchBases`. -/
word_enc_structure encRadixScratchBases : RadixScratchBases where
  keysBase : wordWords, tmpKeysBase : wordWords, cntBase : wordWords

instance : WordEncoding RadixScratchBases := ⟨3, encRadixScratchBases⟩

/-- Per-node step arguments for `prepCompressLeafProg` and `prepRouteNodeSliceProg`. -/
structure RouteSliceStepArgs where
  /-- Subtree loop configuration. -/
  cfg : SubtreeLoopCfg
  /-- Level index `j`. -/
  j : ℕ
  /-- Current node index at level `j`. -/
  curNode : ℕ
  /-- Starting item index `lo` of the node's slice. -/
  lo : ℕ
  /-- Length `lenR` of the node's slice. -/
  lenR : ℕ
  /-- Region selector (`0` for primary seeds, nonzero for alternate seeds). -/
  useAlt : ℕ
  deriving DecidableEq

/-- Faithful `22`-word register encoding of `RouteSliceStepArgs`. -/
word_enc_structure encRouteSliceStepArgs : RouteSliceStepArgs where
  cfg : encSubtreeLoopCfg, j : wordWords, curNode : wordWords,
  lo : wordWords, lenR : wordWords, useAlt : wordWords

instance : WordEncoding RouteSliceStepArgs := ⟨22, encRouteSliceStepArgs⟩

/-- Per-node step arguments for `prepNodeSeedInnerProg` and `prepNodeSeedLeafProg`. -/
structure NodeSeedStepArgs where
  /-- Subtree loop configuration. -/
  cfg : SubtreeLoopCfg
  /-- Word-aligned scratch bases for radix sorting. -/
  rsBases : RadixScratchBases
  /-- Level index `j`. -/
  j : ℕ
  /-- Current node index at level `j`. -/
  curNode : ℕ
  /-- Starting item index `lo` of the node's slice. -/
  lo : ℕ
  /-- Length `lenR` of the node's slice. -/
  lenR : ℕ
  /-- Region selector (`0` for primary seeds, nonzero for alternate seeds). -/
  useAlt : ℕ
  deriving DecidableEq

/-- Faithful `25`-word register encoding of `NodeSeedStepArgs`. -/
word_enc_structure encNodeSeedStepArgs : NodeSeedStepArgs where
  cfg : encSubtreeLoopCfg, rsBases : encRadixScratchBases, j : wordWords,
  curNode : wordWords, lo : wordWords, lenR : wordWords, useAlt : wordWords

instance : WordEncoding NodeSeedStepArgs := ⟨25, encNodeSeedStepArgs⟩

/-! ## Section 2: Shared Read-Only State and Bounds Helpers -/

private theorem resolveSeedBase_state (d : ResolveSeedBaseArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (resolveSeedBaseProg d) = s := by
  dsimp only [resolveSeedBaseProg]
  rw [StateTransitionSpec.clientState_bind,
    (readLevelDesc_state_and_cost ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
      d.cfg.descFieldBits, d.cfg.sc.w, d.j⟩ s).1]
  by_cases h0 : d.useAlt = 0
  · rw [ite_eq_left h0, StateTransitionSpec.clientState_pure]
  · rw [ite_eq_right h0, StateTransitionSpec.clientState_bind,
      (readLevelDesc_state_and_cost ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
        d.cfg.descFieldBits, d.cfg.sc.w, 0⟩ s).1,
      StateTransitionSpec.clientState_pure]

private theorem levelDescAccessPre_of_le {w sb off fb wb l₁ l₂ : ℕ} {s : Memory.State}
    (h : LevelDescAccessPre w ⟨sb, off, fb, wb, l₂⟩ s) (hle : l₁ ≤ l₂) :
    LevelDescAccessPre w ⟨sb, off, fb, wb, l₁⟩ s := by
  obtain ⟨tb, hw, hfb_pos, hfb_w, hbd, hfit, hfr⟩ := h
  have hm : off + (l₁ + 1) * (24 * fb) ≤ off + (l₂ + 1) * (24 * fb) :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ hle)) _
  exact ⟨tb, hw, hfb_pos, hfb_w, hm.trans hbd, Fits.of_le hfit hm, hfr⟩

private theorem levelDescAccessPre_word_bounds {w sb off fb wb ℓ : ℕ} {s : Memory.State}
    (h : LevelDescAccessPre w ⟨sb, off, fb, wb, ℓ⟩ s) :
    wb = w ∧ 5 ≤ w ∧ Fits w (6 * fb + 1) ∧ Fits w ℓ ∧
    (∀ x, x / 4 < w → Fits w x) ∧
    (∀ A, Fits w (A + w) → Fits w ((A + w - 1) / w + 2)) := by
  dsimp only [LevelDescAccessPre, Fits] at h
  obtain ⟨_, hw_eq, hfb_pos, _, _, hfit_bd, _⟩ := h
  have h24 : 24 * fb ≤ off + (ℓ + 1) * (24 * fb) :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)
  have hℓ_le : ℓ ≤ off + (ℓ + 1) * (24 * fb) := by
    have hmul := Nat.le_mul_of_pos_right (ℓ + 1) (show 0 < 24 * fb by omega)
    omega
  have hw5 : 5 ≤ w := by
    by_contra hlt
    have hpow : 2 ^ w ≤ 2 ^ 4 := Nat.pow_le_pow_right Nat.two_pos (by omega)
    omega
  have h4w : ∀ n, 5 ≤ n → 4 * n < 2 ^ n := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [Nat.pow_succ]
      omega
  have h4w_w : 4 * w < 2 ^ w := h4w w hw5
  refine ⟨hw_eq, hw5, Fits.of_le hfit_bd (by omega), Fits.of_le hfit_bd hℓ_le,
    fun x hx => by
      dsimp only [Fits]
      omega,
    fun A hA => ?_⟩
  have hlt : (A + w - 1) / w < A + 1 := (Nat.div_lt_iff_lt_mul (by omega : 0 < w)).mpr (by
    have hAw : A ≤ A * w := Nat.le_mul_of_pos_right A (by omega)
    rw [Nat.succ_mul]
    omega)
  exact Fits.of_le hA (by omega)

private theorem canonical_seedNode_bounds {P : TreeSchedule}
    {sb off fb w n_clmul totalBits j curNode useAlt : ℕ} {mem : ℕ → ℕ}
    (hfb_w : fb ≤ w)
    (hdesc_rep : LevelDescTableRep P (canonicalLayoutOffsets P) sb off fb w n_clmul mem)
    (hdesc_bd : off + (P.depth + 1) * (24 * fb) ≤ totalBits) (hfit_tb : Fits w totalBits)
    (h1j : 1 ≤ j) (hjd : j ≤ P.depth) (hcur : curNode < P.numNodes j) :
    0 < fb ∧ 5 ≤ w ∧ Fits w (seedNodeBitOff P useAlt j curNode) ∧
    Fits w (seedNodeBitOff P useAlt j curNode +
      FeistelPerm.idCompressorSeedBits (P.idBits j) (P.idCompRightUniv j)) ∧
    (j < P.depth →
      P.branchBits j < w ∧
      Fits w (curNode * 2 ^ P.branchBits j) ∧
      (P.usesDoubleTabRouter j →
        Fits w (2 * FeistelPerm.childRouterRep P.epsInv P.alphaInv *
          FeistelPerm.childRouterChars P.epsInv))) := by
  have hfb_pos : 0 < fb := hdesc_rep.fieldBits_pos
  have hr0 := hdesc_rep 0 (Nat.zero_le P.depth)
  have hcap_lt : P.cap < 2 ^ fb := by
    have hn := congrArg LevelDesc.nHigh hr0
    dsimp only [readLevelDescPure, mkCanonicalLevelDesc, TreeSchedule.nHigh] at hn
    rw [ite_eq_left rfl] at hn
    exact hn ▸ readBitsAt_lt _ _ _ _ _
  have hwait_lt : waitRegionOffOf P < 2 ^ fb := by
    have hw0 := congrArg LevelDesc.waitBaseOff hr0
    dsimp only [readLevelDescPure, mkCanonicalLevelDesc, canonicalLayoutOffsets,
      waitBaseOffOf] at hw0
    rw [Finset.range_zero, Finset.sum_empty, add_zero] at hw0
    exact hw0 ▸ readBitsAt_lt _ _ _ _ _
  have hpow_fb : 2 ^ fb ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hfb_w
  obtain ⟨_, hacc0⟩ := levelDesc_access_of_le (s := ⟨mem, sb + packedWords totalBits 1 w⟩)
    rfl hfb_pos hfb_w hdesc_bd hfit_tb le_rfl (Nat.zero_le _)
  obtain ⟨_, hw5, _⟩ := levelDescAccessPre_word_bounds hacc0
  have hreg := seedRegion_le_waitRegion P
  have hsb_le : seedNodeBitOff P useAlt j curNode + P.nodeHashSeedBits j ≤ waitRegionOffOf P := by
    have hbd := (seedNodeBitOff_bounds P useAlt hjd curNode hcur).2
    by_cases ha : useAlt = 0
    · rw [ite_eq_left ha] at hbd
      omega
    · rw [ite_eq_right ha] at hbd
      exact hbd
  have hsb_fit : Fits w (seedNodeBitOff P useAlt j curNode + P.nodeHashSeedBits j) :=
    hsb_le.trans_lt (hwait_lt.trans_le hpow_fb)
  have hid_le : FeistelPerm.idCompressorSeedBits (P.idBits j) (P.idCompRightUniv j) ≤
      P.nodeHashSeedBits j := by
    dsimp only [TreeSchedule.nodeHashSeedBits]
    rw [ite_eq_right (by omega : j ≠ 0)]
    exact Nat.le_add_left _ _
  refine ⟨hfb_pos, hw5, Fits.of_le hsb_fit (Nat.le_add_right _ _),
    Fits.of_le hsb_fit (Nat.add_le_add_left hid_le _), fun hjlt => ?_⟩
  have hnn_fit : Fits w (P.numNodes (j + 1)) :=
    ((P.numNodes_le_cap hjlt).trans_lt hcap_lt).trans_le hpow_fb
  have hbb_le : 2 ^ P.branchBits j ≤ P.numNodes (j + 1) := by
    rw [P.numNodes_succ]
    exact Nat.le_mul_of_pos_left _ (P.numNodes_pos j)
  have hcur_lt : curNode * 2 ^ P.branchBits j < P.numNodes (j + 1) := by
    rw [P.numNodes_succ]
    exact Nat.mul_lt_mul_of_pos_right hcur (Nat.two_pow_pos _)
  refine ⟨(Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp (hbb_le.trans_lt hnn_fit),
    hcur_lt.trans hnn_fit, fun hdt => ?_⟩
  obtain ⟨hc1, _, hcb_le, _⟩ := routerSeedBits_dt_bounds P hdt
  have hrt_le : P.routerSeedBits j ≤ P.nodeHashSeedBits j := by
    dsimp only [TreeSchedule.nodeHashSeedBits]
    rw [ite_eq_right (by omega : j ≠ 0), ite_eq_left hjlt]
    exact Nat.le_add_right _ _
  exact Fits.of_le hsb_fit ((((Nat.le_mul_of_pos_left _ hc1).trans
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))).trans hcb_le).trans
    (hrt_le.trans (Nat.le_add_left _ _)))

private theorem canonical_resolveSeedBase {P : TreeSchedule} {n_clmul w totalBits j useAlt : ℕ}
    {cfg : SubtreeLoopCfg} {s : Memory.State}
    (hw_eq : cfg.sc.w = w) (hfb_w : cfg.descFieldBits ≤ w)
    (halt_eq : useAlt ≠ 0 → cfg.altSeedRegionOff = altSeedRegionOffOf P)
    (hdesc_rep : LevelDescTableRep P (canonicalLayoutOffsets P) cfg.sc.streamBase
      cfg.descBaseOff cfg.descFieldBits w n_clmul s.mem)
    (hdesc_bd : cfg.descBaseOff + (P.depth + 1) * (24 * cfg.descFieldBits) ≤ totalBits)
    (hfit_tb : Fits w totalBits)
    (hfr : cfg.sc.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (hj : j ≤ P.depth) :
    ResolveSeedBasePre w ⟨cfg, j, useAlt⟩ s ∧
    (Memory.spec 0).clientResult s (resolveSeedBaseProg ⟨cfg, j, useAlt⟩) =
      ⟨mkCanonicalLevelDesc P (canonicalLayoutOffsets P) n_clmul j,
        seedLevelBaseOff P useAlt j⟩ ∧
    Memory.FramedTriple w s (resolveSeedBaseProg ⟨cfg, j, useAlt⟩) 96 ∅ fun res t =>
      res =
        ⟨mkCanonicalLevelDesc P (canonicalLayoutOffsets P) n_clmul j,
          seedLevelBaseOff P useAlt j⟩ ∧
      t = s := by
  obtain ⟨hpre, hft⟩ := resolveSeedBase_spec (P := P) (w := w) (d := ⟨cfg, j, useAlt⟩)
    hw_eq hfb_w halt_eq hdesc_rep hdesc_bd hfit_tb hfr hj
  exact ⟨hpre, (clientResult_width w _ s).symm.trans hft.post.2,
    hft.mono le_rfl fun _ _ ⟨ht, hr⟩ => ⟨hr, ht⟩⟩

private theorem canonical_inner_setup {P : TreeSchedule}
    {streamBase clmulBase scratchBase n_clmul w totalBits j curNode useAlt : ℕ}
    {cfg : SubtreeLoopCfg} {s : Memory.State}
    (hsc_eq : cfg.sc = mkCanonicalScalars P w streamBase clmulBase scratchBase n_clmul)
    (hfb_w : cfg.descFieldBits ≤ w)
    (halt_eq : useAlt ≠ 0 → cfg.altSeedRegionOff = altSeedRegionOffOf P)
    (hdesc_rep : LevelDescTableRep P (canonicalLayoutOffsets P) streamBase
      cfg.descBaseOff cfg.descFieldBits w n_clmul s.mem)
    (hdesc_bd : cfg.descBaseOff + (P.depth + 1) * (24 * cfg.descFieldBits) ≤ totalBits)
    (hfit_tb : Fits w totalBits)
    (hfr : streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (h1j : 1 ≤ j) (hjd : j < P.depth) (hcur : curNode < P.numNodes j) :
    0 < cfg.descFieldBits ∧ 5 ≤ w ∧
    Fits w (seedNodeBitOff P useAlt j curNode +
      FeistelPerm.idCompressorSeedBits (P.idBits j) (P.idCompRightUniv j)) ∧
    P.branchBits j < w ∧ Fits w (curNode * 2 ^ P.branchBits j) ∧
    ResolveSeedBasePre w ⟨cfg, j, useAlt⟩ s ∧
    (Memory.spec 0).clientResult s (resolveSeedBaseProg ⟨cfg, j, useAlt⟩) =
      ⟨mkCanonicalLevelDesc P (canonicalLayoutOffsets P) n_clmul j,
        seedLevelBaseOff P useAlt j⟩ ∧
    Memory.FramedTriple w s (resolveSeedBaseProg ⟨cfg, j, useAlt⟩) 96 ∅ (fun res t =>
      res = ⟨mkCanonicalLevelDesc P (canonicalLayoutOffsets P) n_clmul j,
        seedLevelBaseOff P useAlt j⟩ ∧
      t = s) ∧
    LevelDescAccessPre w ⟨cfg.sc.streamBase, cfg.descBaseOff, cfg.descFieldBits,
      cfg.sc.w, j + 1⟩ s ∧
    (Memory.spec 0).clientResult s (readLevelDescGenProg
      ⟨cfg.sc.streamBase, cfg.descBaseOff, cfg.descFieldBits, cfg.sc.w, j + 1⟩) =
      mkCanonicalLevelDesc P (canonicalLayoutOffsets P) n_clmul (j + 1) ∧
    Memory.FramedTriple w s (readLevelDescGenProg
      ⟨cfg.sc.streamBase, cfg.descBaseOff, cfg.descFieldBits, cfg.sc.w, j + 1⟩) 48 ∅
      (fun dNext t =>
        dNext = mkCanonicalLevelDesc P (canonicalLayoutOffsets P) n_clmul (j + 1) ∧ t = s) ∧
    BuildStepCoordPre w ⟨cfg.sc,
      (mkCanonicalLevelDesc P (canonicalLayoutOffsets P) n_clmul j).toStepParent,
      (mkCanonicalLevelDesc P (canonicalLayoutOffsets P) n_clmul (j + 1)).toStepChild,
      0, 0, 0, 0⟩ s ∧
    (Memory.spec 0).clientResult s (buildStepCoordGenProg ⟨cfg.sc,
      (mkCanonicalLevelDesc P (canonicalLayoutOffsets P) n_clmul j).toStepParent,
      (mkCanonicalLevelDesc P (canonicalLayoutOffsets P) n_clmul (j + 1)).toStepChild,
      0, 0, 0, 0⟩) =
      mkStepCoordParams P j w streamBase 0 0 0 0 clmulBase scratchBase n_clmul := by
  have hw_eq : cfg.sc.w = w := congrArg SharedEvalScalars.w hsc_eq
  have hsb_eq : cfg.sc.streamBase = streamBase := congrArg SharedEvalScalars.streamBase hsc_eq
  obtain ⟨hfb_pos, hw5, _, hfit_id, hinner⟩ :=
    canonical_seedNode_bounds (useAlt := useAlt) hfb_w hdesc_rep hdesc_bd hfit_tb h1j hjd.le hcur
  obtain ⟨hbb_w, hfbc, hdt_fit⟩ := hinner hjd
  obtain ⟨hres_pre, hres_eq, hres_ft⟩ := canonical_resolveSeedBase hw_eq hfb_w halt_eq
    (hsb_eq.symm ▸ hdesc_rep) hdesc_bd hfit_tb (hsb_eq.symm ▸ hfr) hjd.le
  obtain ⟨hbd_nx, hnx_pre⟩ := levelDesc_access_of_le hw_eq hfb_pos hfb_w hdesc_bd hfit_tb
    (hsb_eq.symm ▸ hfr) hjd
  obtain ⟨hbs_pre, hbs_res⟩ := buildStepCoord_canonical_eq P (canonicalLayoutOffsets P)
    (streamBase := streamBase) (clmulBase := clmulBase) (scratchBase := scratchBase)
    (n_clmul := n_clmul) (pBase := 0) (pStride := 0) (cBase := 0) (cStride := 0) (s := s)
    (by omega) h1j hjd hdt_fit
  obtain ⟨_, _, hnx_res⟩ := readLevelDesc_state_and_cost ⟨cfg.sc.streamBase, cfg.descBaseOff,
    cfg.descFieldBits, cfg.sc.w, j + 1⟩ s
  have hrnx_eq : readLevelDescPure ⟨cfg.sc.streamBase, cfg.descBaseOff, cfg.descFieldBits,
      cfg.sc.w, j + 1⟩ s.mem =
      mkCanonicalLevelDesc P (canonicalLayoutOffsets P) n_clmul (j + 1) := by
    rw [hw_eq, hsb_eq]
    exact hdesc_rep (j + 1) hjd
  have hft_nx := (readLevelDesc_framedTriple (s := s)
    (loc := ⟨cfg.sc.streamBase, cfg.descBaseOff, cfg.descFieldBits, cfg.sc.w, j + 1⟩)
    hw_eq hfb_pos hbd_nx (by omega) (hsb_eq.symm ▸ hfr)).mono le_rfl
    fun _ _ ⟨hd, ht⟩ => And.intro (hd.trans hrnx_eq) ht
  exact ⟨hfb_pos, hw5, hfit_id, hbb_w, hfbc, hres_pre, hres_eq, hres_ft, hnx_pre,
    hnx_res.trans hrnx_eq, hft_nx, hsc_eq.symm ▸ hbs_pre, hsc_eq.symm ▸ hbs_res⟩

/-! ## Section 3: Leaf Compression Environment Builder (`prepCompressLeafProg`) -/

/-- Build `CompressLeafEnv` directly from `LevelDesc` for leaf level `j = depth`. -/
@[expose] def prepCompressLeafProg (d : RouteSliceStepArgs) : Memory.Prog CompressLeafEnv := do
  let res ← resolveSeedBaseProg ⟨d.cfg, d.j, d.useAlt⟩
  let dj := res.desc
  let nodeBitOff := res.seedBaseOff + d.curNode * dj.nodeHashSeedBits
  let dPrev ← readLevelDescGenProg ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
    d.cfg.sc.w, d.j - 1⟩
  let fb := d.cfg.descFieldBits
  let tp : TrinomialEvalParams :=
    { w := d.cfg.sc.w, streamBase := d.cfg.sc.streamBase, seedBitOff := nodeBitOff,
      clmulBase := d.cfg.sc.clmulBase, bTri := d.cfg.sc.bTri, scratchBase := d.cfg.sc.scratchBase,
      cEff := dj.triIdCeff, halfLimbs := dj.triIdHalfLimbs, kDeg := 2, sOut := dj.idBits }
  let buf : ItemBufEnv :=
    ⟨d.cfg.sc.w, d.cfg.sc.streamBase, d.cfg.workSubtreeItemsOff, fb, 6 * fb + 1⟩
  pure ⟨buf, d.lo, d.lenR, dPrev.remBits, tp⟩

/-- Safety domain for `prepCompressLeafProg`. -/
@[expose] def PrepCompressLeafPre (w : ℕ) (d : RouteSliceStepArgs) (s : Memory.State) : Prop :=
  1 ≤ d.j ∧
  ResolveSeedBasePre w ⟨d.cfg, d.j, d.useAlt⟩ s ∧
  (let res := (Memory.spec 0).clientResult s (resolveSeedBaseProg ⟨d.cfg, d.j, d.useAlt⟩)
   Fits w (res.seedBaseOff + d.curNode * res.desc.nodeHashSeedBits))

/-- Parameter-free `Realizes .exact` certificate for `prepCompressLeafProg`. -/
theorem realizes_prepCompressLeaf :
    Realizes .exact prepCompressLeafProg WordEncoding.encode WordEncoding.encode
      PrepCompressLeafPre (fun _ _ => 0) := by
  realize [realizes_resolveSeedBase, realizes_readLevelDescGen]
  all_goals
    obtain ⟨h1, hrm_p, hfit_nb⟩ := h
    obtain ⟨_, hw5, hfit_st, _, _, _⟩ := levelDescAccessPre_word_bounds hrm_p.1
    have hpow5 : 2 ^ 5 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw5
    try rw [resolveSeedBase_state] at *
    dsimp only [Fits] at *
    first
      | exact hrm_p
      | exact levelDescAccessPre_of_le hrm_p.1 (Nat.sub_le _ _)
      | omega

/-- Canonical `PrepCompressLeafPre` and `Memory.FramedTriple` specification (`cost ≤ 144`,
read-only `∅`) for `prepCompressLeafProg` against `LevelDescTableRep`. -/
theorem prepCompressLeaf_spec {P : TreeSchedule} {n_clmul w totalBits : ℕ}
    {d : RouteSliceStepArgs} {s : Memory.State}
    (hw_eq : d.cfg.sc.w = w) (hbTri_eq : d.cfg.sc.bTri = clmulChunkBits n_clmul)
    (hfb_w : d.cfg.descFieldBits ≤ w)
    (halt_eq : d.useAlt ≠ 0 → d.cfg.altSeedRegionOff = altSeedRegionOffOf P)
    (hdesc_rep : LevelDescTableRep P (canonicalLayoutOffsets P) d.cfg.sc.streamBase
      d.cfg.descBaseOff d.cfg.descFieldBits w n_clmul s.mem)
    (hdesc_bd : d.cfg.descBaseOff + (P.depth + 1) * (24 * d.cfg.descFieldBits) ≤ totalBits)
    (hfit_tb : Fits w totalBits)
    (hfr : d.cfg.sc.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (h2j : 2 ≤ d.j) (hjd : d.j ≤ P.depth) (hcur : d.curNode < P.numNodes d.j) :
    PrepCompressLeafPre w d s ∧
    Memory.FramedTriple w s (prepCompressLeafProg d) 144 ∅ fun res t =>
      t = s ∧
      res =
        { buf := ⟨w, d.cfg.sc.streamBase, d.cfg.workSubtreeItemsOff,
            d.cfg.descFieldBits, 6 * d.cfg.descFieldBits + 1⟩
          lo := d.lo
          len := d.lenR
          remPrev := P.remBits (d.j - 1)
          tp := mkIdTriParams P d.j w d.cfg.sc.streamBase
            (seedNodeBitOff P d.useAlt d.j d.curNode)
            d.cfg.sc.clmulBase d.cfg.sc.scratchBase n_clmul } := by
  have h1j : 1 ≤ d.j := by omega
  obtain ⟨hfb_pos, hw5, hfit_nb, _, _⟩ :=
    canonical_seedNode_bounds (useAlt := d.useAlt) hfb_w hdesc_rep hdesc_bd hfit_tb h1j hjd hcur
  obtain ⟨hres_pre, hres_eq, hres_ft⟩ :=
    canonical_resolveSeedBase hw_eq hfb_w halt_eq hdesc_rep hdesc_bd hfit_tb hfr hjd
  obtain ⟨hbd_p, _⟩ := levelDesc_access_of_le hw_eq hfb_pos hfb_w hdesc_bd hfit_tb hfr
    (show d.j - 1 ≤ P.depth by omega)
  have hft_p := readLevelDesc_framedTriple (s := s)
    (loc := ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits, d.cfg.sc.w, d.j - 1⟩)
    hw_eq hfb_pos hbd_p (by omega) hfr
  have hrp_eq := hdesc_rep (d.j - 1) (by omega)
  rw [← hw_eq] at hrp_eq
  refine ⟨⟨h1j, hres_pre, by
    dsimp only
    rw [hres_eq]
    exact hfit_nb⟩, ?_⟩
  dsimp only [prepCompressLeafProg]
  change Memory.FramedTriple _ s _ (96 + (48 + 0)) ∅ _
  refine FramedTriple.call_eq hres_ft subset_rfl ?_
  refine FramedTriple.call_eq hft_p subset_rfl ?_
  refine Memory.FramedTriple.pure ⟨rfl, ?_⟩
  dsimp only
  rw [hrp_eq]
  dsimp only [mkCanonicalLevelDesc, mkIdTriParams, seedNodeBitOff]
  simp only [ite_eq_left h1j, ite_eq_left (show 1 ≤ d.j - 1 ∧ d.j - 1 < P.depth by omega),
    hw_eq, hbTri_eq]

/-! ## Section 4: Leaf Node-Seed Trial Environment Builder (`prepNodeSeedLeafProg`) -/

/-- Build `NodeSeedTrialInput` directly from `LevelDesc` for leaf level `j = depth`. -/
@[expose] def prepNodeSeedLeafProg (d : NodeSeedStepArgs) : Memory.Prog NodeSeedTrialInput := do
  let res ← resolveSeedBaseProg ⟨d.cfg, d.j, d.useAlt⟩
  let dj := res.desc
  let nodeBitOff := res.seedBaseOff + d.curNode * dj.nodeHashSeedBits
  let radBits := (dj.idBits + 3) / 4
  let cntWords := ((1 <<< radBits) * d.cfg.ptrBits + d.cfg.sc.w - 1) / d.cfg.sc.w + 2
  let stride := 6 * d.cfg.descFieldBits + 1
  pure
    { env :=
        { tp :=
            { w := d.cfg.sc.w, streamBase := d.cfg.sc.streamBase, seedBitOff := nodeBitOff,
              clmulBase := d.cfg.sc.clmulBase, bTri := d.cfg.sc.bTri,
              scratchBase := d.cfg.sc.scratchBase, cEff := dj.triIdCeff,
              halfLimbs := dj.triIdHalfLimbs, kDeg := 2, sOut := dj.idBits }
          rs :=
            { keysBase := d.rsBases.keysBase, valsBase := 0, tmpKeysBase := d.rsBases.tmpKeysBase,
              tmpValsBase := 0, cntBase := d.rsBases.cntBase, cntWords := cntWords, len := d.lenR,
              keyBits := dj.idBits, valBits := 0, radBits := radBits, cntBits := d.cfg.ptrBits,
              w := d.cfg.sc.w }
          rp :=
            { usesDoubleTab := 0, dt := ⟨0, 0, 0, 0, 0, 0, 0⟩,
              tri := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ }
          cnt := ⟨d.cfg.sc.w, d.cfg.sc.streamBase, d.cfg.workBucketCntOff, d.cfg.ptrBits, 0⟩
          w := d.cfg.sc.w
          streamBase := d.cfg.sc.streamBase
          isInner := 0
          itemsBitOff := d.cfg.workSubtreeItemsOff + d.lo * stride
          itemStride := stride
          xRRelOff := d.cfg.descFieldBits
          xLBits := dj.idBits
          xRBits := d.cfg.descFieldBits
          branchBits := 0
          maskBranch := 0
          nLowNext := 0
          nHighNext := 0 }
      sb := ⟨d.cfg.sc.streamBase, d.cfg.sc.w, 1⟩
      seedBitOff := nodeBitOff
      seedBits := dj.nodeHashSeedBits }

/-- Safety domain for `prepNodeSeedLeafProg`. -/
@[expose] def PrepNodeSeedLeafPre (w : ℕ) (d : NodeSeedStepArgs) (s : Memory.State) : Prop :=
  ResolveSeedBasePre w ⟨d.cfg, d.j, d.useAlt⟩ s ∧
  Fits w (d.cfg.workSubtreeItemsOff + d.lo * (6 * d.cfg.descFieldBits + 1)) ∧
  (let res := (Memory.spec 0).clientResult s (resolveSeedBaseProg ⟨d.cfg, d.j, d.useAlt⟩)
   (res.desc.idBits + 3) / 4 < w ∧
   Fits w (2 ^ ((res.desc.idBits + 3) / 4) * d.cfg.ptrBits + w) ∧
   Fits w (res.seedBaseOff + d.curNode * res.desc.nodeHashSeedBits))

/-- Parameter-free `Realizes .exact` certificate for `prepNodeSeedLeafProg`. -/
theorem realizes_prepNodeSeedLeaf :
    Realizes .exact prepNodeSeedLeafProg WordEncoding.encode WordEncoding.encode
      PrepNodeSeedLeafPre (fun _ _ => 0) := by
  realize [realizes_resolveSeedBase]
  all_goals
    obtain ⟨hrm_p, hfit_it, hrad_w, hfit_rc, hfit_nb⟩ := h
    obtain ⟨hw_eq, hw5, hfit_st, _, hdiv4, hpw⟩ := levelDescAccessPre_word_bounds hrm_p.1
    have hpow5 : 2 ^ 5 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw5
    have hpow_rad := Nat.pow_lt_pow_right Nat.one_lt_two hrad_w
    have hid3 := hdiv4 _ hrad_w
    have hpw_fit := hpw _ hfit_rc
    first
      | exact hrm_p
      | (try rw [hw_eq]
         try rw [Nat.shiftLeft_eq, one_mul]
         dsimp only [Fits] at *
         omega)

/-- Canonical `PrepNodeSeedLeafPre` and `Memory.FramedTriple` specification (`cost ≤ 96`,
read-only `∅`) for `prepNodeSeedLeafProg` against `LevelDescTableRep`. -/
theorem prepNodeSeedLeaf_spec {P : TreeSchedule} {n_clmul w totalBits : ℕ}
    {d : NodeSeedStepArgs} {s : Memory.State}
    (hw_eq : d.cfg.sc.w = w) (hbTri_eq : d.cfg.sc.bTri = clmulChunkBits n_clmul)
    (hfb_w : d.cfg.descFieldBits ≤ w)
    (halt_eq : d.useAlt ≠ 0 → d.cfg.altSeedRegionOff = altSeedRegionOffOf P)
    (hdesc_rep : LevelDescTableRep P (canonicalLayoutOffsets P) d.cfg.sc.streamBase
      d.cfg.descBaseOff d.cfg.descFieldBits w n_clmul s.mem)
    (hdesc_bd : d.cfg.descBaseOff + (P.depth + 1) * (24 * d.cfg.descFieldBits) ≤ totalBits)
    (hfit_tb : Fits w totalBits)
    (hfr : d.cfg.sc.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (h1j : 1 ≤ d.j) (hjd : d.j ≤ P.depth) (hcur : d.curNode < P.numNodes d.j)
    (hfit_it : Fits w (d.cfg.workSubtreeItemsOff + d.lo * (6 * d.cfg.descFieldBits + 1)))
    (hrad_w : (P.idBits d.j + 3) / 4 < w)
    (hfit_rc : Fits w (2 ^ ((P.idBits d.j + 3) / 4) * d.cfg.ptrBits + w)) :
    PrepNodeSeedLeafPre w d s ∧
    Memory.FramedTriple w s (prepNodeSeedLeafProg d) 96 ∅ fun res t =>
      t = s ∧
      res =
        { env :=
            { tp := mkIdTriParams P d.j w d.cfg.sc.streamBase
                (seedNodeBitOff P d.useAlt d.j d.curNode)
                d.cfg.sc.clmulBase d.cfg.sc.scratchBase n_clmul
              rs :=
                { keysBase := d.rsBases.keysBase, valsBase := 0,
                  tmpKeysBase := d.rsBases.tmpKeysBase, tmpValsBase := 0,
                  cntBase := d.rsBases.cntBase,
                  cntWords := packedWords (2 ^ ((P.idBits d.j + 3) / 4)) d.cfg.ptrBits w,
                  len := d.lenR, keyBits := P.idBits d.j, valBits := 0,
                  radBits := (P.idBits d.j + 3) / 4, cntBits := d.cfg.ptrBits, w := w }
              rp :=
                { usesDoubleTab := 0, dt := ⟨0, 0, 0, 0, 0, 0, 0⟩,
                  tri := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ }
              cnt := ⟨w, d.cfg.sc.streamBase, d.cfg.workBucketCntOff, d.cfg.ptrBits, 0⟩
              w := w
              streamBase := d.cfg.sc.streamBase
              isInner := 0
              itemsBitOff := d.cfg.workSubtreeItemsOff + d.lo * (6 * d.cfg.descFieldBits + 1)
              itemStride := 6 * d.cfg.descFieldBits + 1
              xRRelOff := d.cfg.descFieldBits
              xLBits := P.idBits d.j
              xRBits := d.cfg.descFieldBits
              branchBits := 0
              maskBranch := 0
              nLowNext := 0
              nHighNext := 0 }
          sb := ⟨d.cfg.sc.streamBase, w, 1⟩
          seedBitOff := seedNodeBitOff P d.useAlt d.j d.curNode
          seedBits := P.nodeHashSeedBits d.j } := by
  obtain ⟨_, _, hfit_nb, _, _⟩ :=
    canonical_seedNode_bounds (useAlt := d.useAlt) hfb_w hdesc_rep hdesc_bd hfit_tb h1j hjd hcur
  obtain ⟨hres_pre, hres_eq, hres_ft⟩ :=
    canonical_resolveSeedBase hw_eq hfb_w halt_eq hdesc_rep hdesc_bd hfit_tb hfr hjd
  refine ⟨⟨hres_pre, hfit_it, by
    dsimp only
    rw [hres_eq]
    dsimp only [mkCanonicalLevelDesc]
    rw [ite_eq_left h1j]
    exact ⟨hrad_w, hfit_rc, hfit_nb⟩⟩, ?_⟩
  dsimp only [prepNodeSeedLeafProg]
  change Memory.FramedTriple _ s _ (96 + 0) ∅ _
  refine FramedTriple.call_eq hres_ft subset_rfl ?_
  refine Memory.FramedTriple.pure ⟨rfl, ?_⟩
  dsimp only [mkCanonicalLevelDesc, mkIdTriParams, seedNodeBitOff, packedWords]
  simp only [ite_eq_left h1j, hw_eq, hbTri_eq, Nat.shiftLeft_eq, one_mul]

/-! ## Section 5: Inner Node-Seed Trial Environment Builder (`prepNodeSeedInnerProg`) -/

/-- Build `NodeSeedTrialInput` directly from `LevelDesc` for inner level `1 ≤ j < depth`. -/
@[expose] def prepNodeSeedInnerProg (d : NodeSeedStepArgs) : Memory.Prog NodeSeedTrialInput := do
  let res ← resolveSeedBaseProg ⟨d.cfg, d.j, d.useAlt⟩
  let dj := res.desc
  let dNext ← readLevelDescGenProg ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
    d.cfg.sc.w, d.j + 1⟩
  let nodeBitOff := res.seedBaseOff + d.curNode * dj.nodeHashSeedBits
  let scp ← buildStepCoordGenProg ⟨d.cfg.sc, dj.toStepParent, dNext.toStepChild, 0, 0, 0, 0⟩
  let rp := setRouterBitOff scp.routerTemplate (nodeBitOff + dj.idSeedBits)
  let radBits := (dj.idBits + 3) / 4
  let cntWords := ((1 <<< radBits) * d.cfg.ptrBits + d.cfg.sc.w - 1) / d.cfg.sc.w + 2
  let stride := 6 * d.cfg.descFieldBits + 1
  pure
    { env :=
        { tp :=
            { w := d.cfg.sc.w, streamBase := d.cfg.sc.streamBase, seedBitOff := nodeBitOff,
              clmulBase := d.cfg.sc.clmulBase, bTri := d.cfg.sc.bTri,
              scratchBase := d.cfg.sc.scratchBase, cEff := dj.triIdCeff,
              halfLimbs := dj.triIdHalfLimbs, kDeg := 2, sOut := dj.idBits }
          rs :=
            { keysBase := d.rsBases.keysBase, valsBase := 0, tmpKeysBase := d.rsBases.tmpKeysBase,
              tmpValsBase := 0, cntBase := d.rsBases.cntBase, cntWords := cntWords, len := d.lenR,
              keyBits := dj.idBits, valBits := 0, radBits := radBits, cntBits := d.cfg.ptrBits,
              w := d.cfg.sc.w }
          rp := rp
          cnt := ⟨d.cfg.sc.w, d.cfg.sc.streamBase, d.cfg.workBucketCntOff, d.cfg.ptrBits,
            1 <<< dj.branchBits⟩
          w := d.cfg.sc.w
          streamBase := d.cfg.sc.streamBase
          isInner := 1
          itemsBitOff := d.cfg.workSubtreeItemsOff + d.lo * stride
          itemStride := stride
          xRRelOff := d.cfg.descFieldBits
          xLBits := dj.idBits
          xRBits := d.cfg.descFieldBits
          branchBits := dj.branchBits
          maskBranch := (1 <<< dj.branchBits) - 1
          nLowNext := dNext.nLow
          nHighNext := dNext.nHigh }
      sb := ⟨d.cfg.sc.streamBase, d.cfg.sc.w, 1⟩
      seedBitOff := nodeBitOff
      seedBits := dj.nodeHashSeedBits }

/-- Safety domain for `prepNodeSeedInnerProg`. -/
@[expose] def PrepNodeSeedInnerPre (w : ℕ) (d : NodeSeedStepArgs) (s : Memory.State) : Prop :=
  ResolveSeedBasePre w ⟨d.cfg, d.j, d.useAlt⟩ s ∧
  LevelDescAccessPre w ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
    d.cfg.sc.w, d.j + 1⟩ s ∧
  Fits w (d.cfg.workSubtreeItemsOff + d.lo * (6 * d.cfg.descFieldBits + 1)) ∧
  (let res := (Memory.spec 0).clientResult s (resolveSeedBaseProg ⟨d.cfg, d.j, d.useAlt⟩)
   let dNext := (Memory.spec 0).clientResult s
     (readLevelDescGenProg ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
       d.cfg.sc.w, d.j + 1⟩)
   BuildStepCoordPre w ⟨d.cfg.sc, res.desc.toStepParent, dNext.toStepChild, 0, 0, 0, 0⟩ s ∧
   (res.desc.idBits + 3) / 4 < w ∧
   Fits w (2 ^ ((res.desc.idBits + 3) / 4) * d.cfg.ptrBits + w) ∧
   res.desc.branchBits < w ∧
   Fits w (res.seedBaseOff + d.curNode * res.desc.nodeHashSeedBits + res.desc.idSeedBits))

/-- Parameter-free `Realizes .exact` certificate for `prepNodeSeedInnerProg`. -/
theorem realizes_prepNodeSeedInner :
    Realizes .exact prepNodeSeedInnerProg WordEncoding.encode WordEncoding.encode
      PrepNodeSeedInnerPre (fun _ _ => 0) := by
  realize [realizes_resolveSeedBase, realizes_readLevelDescGen, realizes_buildStepCoordGen]
  all_goals
    obtain ⟨hrm_p, hnx_p, hfit_it, hbc_p, hrad_w, hfit_rc, hbb_w, hfit_id⟩ := h
    obtain ⟨hw_eq, hw5, hfit_st, hfj1, hdiv4, hpw⟩ := levelDescAccessPre_word_bounds hnx_p
    have hpow5 : 2 ^ 5 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw5
    have hpow_rad := Nat.pow_lt_pow_right Nat.one_lt_two hrad_w
    have hpow_bb := Nat.pow_lt_pow_right Nat.one_lt_two hbb_w
    have hbb_pos : 0 < 2 ^ ((Memory.spec 0).clientResult s
        (resolveSeedBaseProg ⟨d.cfg, d.j, d.useAlt⟩)).desc.branchBits := Nat.two_pow_pos _
    have hid3 := hdiv4 _ hrad_w
    have hpw_fit := hpw _ hfit_rc
    try rw [resolveSeedBase_state] at *
    try rw [(readLevelDesc_state_and_cost ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
      d.cfg.descFieldBits, d.cfg.sc.w, d.j + 1⟩ s).1] at *
    first
      | exact hrm_p
      | exact hnx_p
      | exact hbc_p
      | (try rw [hw_eq]
         try rw [Nat.shiftLeft_eq, one_mul]
         dsimp only [Fits] at *
         omega)

/-- Canonical `PrepNodeSeedInnerPre` and `Memory.FramedTriple` specification (`cost ≤ 144`,
read-only `∅`) for `prepNodeSeedInnerProg` against `LevelDescTableRep`. -/
theorem prepNodeSeedInner_spec {P : TreeSchedule}
    {streamBase clmulBase scratchBase n_clmul w totalBits : ℕ}
    {d : NodeSeedStepArgs} {s : Memory.State}
    (hsc_eq : d.cfg.sc = mkCanonicalScalars P w streamBase clmulBase scratchBase n_clmul)
    (hfb_w : d.cfg.descFieldBits ≤ w)
    (halt_eq : d.useAlt ≠ 0 → d.cfg.altSeedRegionOff = altSeedRegionOffOf P)
    (hdesc_rep : LevelDescTableRep P (canonicalLayoutOffsets P) streamBase
      d.cfg.descBaseOff d.cfg.descFieldBits w n_clmul s.mem)
    (hdesc_bd : d.cfg.descBaseOff + (P.depth + 1) * (24 * d.cfg.descFieldBits) ≤ totalBits)
    (hfit_tb : Fits w totalBits)
    (hfr : streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (h1j : 1 ≤ d.j) (hjd : d.j < P.depth) (hcur : d.curNode < P.numNodes d.j)
    (hfit_it : Fits w (d.cfg.workSubtreeItemsOff + d.lo * (6 * d.cfg.descFieldBits + 1)))
    (hrad_w : (P.idBits d.j + 3) / 4 < w)
    (hfit_rc : Fits w (2 ^ ((P.idBits d.j + 3) / 4) * d.cfg.ptrBits + w)) :
    PrepNodeSeedInnerPre w d s ∧
    Memory.FramedTriple w s (prepNodeSeedInnerProg d) 144 ∅ fun res t =>
      t = s ∧
      res =
        { env :=
            { tp := mkIdTriParams P d.j w streamBase
                (seedNodeBitOff P d.useAlt d.j d.curNode) clmulBase scratchBase n_clmul
              rs :=
                { keysBase := d.rsBases.keysBase, valsBase := 0,
                  tmpKeysBase := d.rsBases.tmpKeysBase, tmpValsBase := 0,
                  cntBase := d.rsBases.cntBase,
                  cntWords := packedWords (2 ^ ((P.idBits d.j + 3) / 4)) d.cfg.ptrBits w,
                  len := d.lenR, keyBits := P.idBits d.j, valBits := 0,
                  radBits := (P.idBits d.j + 3) / 4, cntBits := d.cfg.ptrBits, w := w }
              rp := mkRouterEvalParams P d.j w streamBase
                (seedNodeBitOff P d.useAlt d.j d.curNode +
                  FeistelPerm.idCompressorSeedBits (P.idBits d.j) (P.idCompRightUniv d.j))
                clmulBase scratchBase n_clmul
              cnt := ⟨w, streamBase, d.cfg.workBucketCntOff, d.cfg.ptrBits, 2 ^ P.branchBits d.j⟩
              w := w
              streamBase := streamBase
              isInner := 1
              itemsBitOff := d.cfg.workSubtreeItemsOff + d.lo * (6 * d.cfg.descFieldBits + 1)
              itemStride := 6 * d.cfg.descFieldBits + 1
              xRRelOff := d.cfg.descFieldBits
              xLBits := P.idBits d.j
              xRBits := d.cfg.descFieldBits
              branchBits := P.branchBits d.j
              maskBranch := 2 ^ P.branchBits d.j - 1
              nLowNext := P.nLow (d.j + 1)
              nHighNext := P.nHigh (d.j + 1) }
          sb := ⟨streamBase, w, 1⟩
          seedBitOff := seedNodeBitOff P d.useAlt d.j d.curNode
          seedBits := P.nodeHashSeedBits d.j } := by
  obtain ⟨_, _, hfit_id, hbb_w, _, hres_pre, hres_eq, hres_ft, hnx_pre, hnx_res, hft_nx,
    hbs_pre, hbs_res⟩ := canonical_inner_setup hsc_eq hfb_w halt_eq hdesc_rep hdesc_bd hfit_tb hfr
    h1j hjd hcur
  refine ⟨⟨hres_pre, hnx_pre, hfit_it, by
    dsimp only
    rw [hres_eq, hnx_res]
    refine ⟨hbs_pre, ?_⟩
    dsimp only [mkCanonicalLevelDesc]
    simp only [ite_eq_left h1j, ite_eq_left hjd]
    exact ⟨hrad_w, hfit_rc, hbb_w, hfit_id⟩⟩, ?_⟩
  dsimp only [prepNodeSeedInnerProg]
  change Memory.FramedTriple _ s _ (96 + (48 + (0 + 0))) ∅ _
  refine FramedTriple.call_eq hres_ft subset_rfl ?_
  refine FramedTriple.call_eq hft_nx subset_rfl ?_
  refine FramedTriple.call_eq (buildStepCoord_framedTriple w _ s) subset_rfl ?_
  refine Memory.FramedTriple.pure ⟨rfl, ?_⟩
  dsimp only
  rw [hbs_res, hsc_eq]
  dsimp only [mkStepCoordParams, mkCanonicalScalars, mkCanonicalLevelDesc, mkIdTriParams,
    seedNodeBitOff, packedWords]
  simp only [setRouterBitOff_mkRouterTemplate, ite_eq_left h1j, ite_eq_left hjd,
    Nat.shiftLeft_eq, one_mul]

/-! ## Section 6: Inner Slice-Routing Environment Builder (`prepRouteNodeSliceProg`) -/

/-- Build `RouteNodeSliceEnv` directly from `LevelDesc` for inner level `1 ≤ j < depth`. -/
@[expose] def prepRouteNodeSliceProg (d : RouteSliceStepArgs) :
    Memory.Prog RouteNodeSliceEnv := do
  let res ← resolveSeedBaseProg ⟨d.cfg, d.j, d.useAlt⟩
  let dj := res.desc
  let dNext ← readLevelDescGenProg ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
    d.cfg.sc.w, d.j + 1⟩
  let remPrev ←
    if d.j = 1 then pure 0
    else do
      let dPrev ← readLevelDescGenProg ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
        d.cfg.descFieldBits, d.cfg.sc.w, d.j - 1⟩
      pure dPrev.remBits
  let nodeBitOff := res.seedBaseOff + d.curNode * dj.nodeHashSeedBits
  let scp ← buildStepCoordGenProg ⟨d.cfg.sc, dj.toStepParent, dNext.toStepChild, 0, 0, 0, 0⟩
  let rp := setRouterBitOff scp.routerTemplate (nodeBitOff + dj.idSeedBits)
  let buf : ItemBufEnv :=
    ⟨d.cfg.sc.w, d.cfg.sc.streamBase, d.cfg.workSubtreeItemsOff, d.cfg.descFieldBits,
      6 * d.cfg.descFieldBits + 1⟩
  let cnt : BucketCntEnv :=
    ⟨d.cfg.sc.w, d.cfg.sc.streamBase, d.cfg.workBucketCntOff, d.cfg.ptrBits, 1 <<< dj.branchBits⟩
  let tp : TrinomialEvalParams :=
    { w := d.cfg.sc.w, streamBase := d.cfg.sc.streamBase, seedBitOff := nodeBitOff,
      clmulBase := d.cfg.sc.clmulBase, bTri := d.cfg.sc.bTri,
      scratchBase := d.cfg.sc.scratchBase, cEff := dj.triIdCeff,
      halfLimbs := dj.triIdHalfLimbs, kDeg := 2, sOut := dj.idBits }
  pure
    { route :=
        { buf := buf, cnt := cnt, lo := d.lo, len := d.lenR,
          isLvlOne := if d.j = 1 then 1 else 0, remPrev := remPrev,
          baseChild := d.curNode <<< dj.branchBits, branchBits := dj.branchBits,
          maskBranch := (1 <<< dj.branchBits) - 1, idBitsSucc := dNext.idBits,
          maskIdSucc := (1 <<< dNext.idBits) - 1, tp := tp, rp := rp }
      tgtBitOff := d.cfg.workRadixArrOff
      ptrBits := d.cfg.ptrBits }

/-- Safety domain for `prepRouteNodeSliceProg`. -/
@[expose] def PrepRouteNodeSlicePre (w : ℕ) (d : RouteSliceStepArgs) (s : Memory.State) : Prop :=
  1 ≤ d.j ∧
  ResolveSeedBasePre w ⟨d.cfg, d.j, d.useAlt⟩ s ∧
  LevelDescAccessPre w ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
    d.cfg.sc.w, d.j + 1⟩ s ∧
  (let res := (Memory.spec 0).clientResult s (resolveSeedBaseProg ⟨d.cfg, d.j, d.useAlt⟩)
   let dNext := (Memory.spec 0).clientResult s
     (readLevelDescGenProg ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
       d.cfg.sc.w, d.j + 1⟩)
   BuildStepCoordPre w ⟨d.cfg.sc, res.desc.toStepParent, dNext.toStepChild, 0, 0, 0, 0⟩ s ∧
   res.desc.branchBits < w ∧
   dNext.idBits < w ∧
   Fits w (d.curNode * 2 ^ res.desc.branchBits) ∧
   Fits w (res.seedBaseOff + d.curNode * res.desc.nodeHashSeedBits + res.desc.idSeedBits))

/-- Parameter-free `Realizes .exact` certificate for `prepRouteNodeSliceProg`. -/
theorem realizes_prepRouteNodeSlice :
    Realizes .exact prepRouteNodeSliceProg WordEncoding.encode WordEncoding.encode
      PrepRouteNodeSlicePre (fun _ _ => 0) := by
  realize [realizes_resolveSeedBase, realizes_readLevelDescGen, realizes_buildStepCoordGen]
  all_goals
    obtain ⟨h1, hrm_p, hnx_p, hbc_p, hbb_w, hid_w, hfbc, hfit_id⟩ := h
    obtain ⟨_, hw5, hfit_st, hfj1, _, _⟩ := levelDescAccessPre_word_bounds hnx_p
    have hpow5 : 2 ^ 5 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw5
    have hbb0 := Nat.two_pow_pos ((Memory.spec 0).clientResult s
      (resolveSeedBaseProg ⟨d.cfg, d.j, d.useAlt⟩)).desc.branchBits
    have hid0 := Nat.two_pow_pos ((Memory.spec 0).clientResult s (readLevelDescGenProg
      ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits, d.cfg.sc.w, d.j + 1⟩)).idBits
    have hbb := Nat.pow_lt_pow_right Nat.one_lt_two hbb_w
    have hid := Nat.pow_lt_pow_right Nat.one_lt_two hid_w
    try rw [resolveSeedBase_state] at *
    try rw [(readLevelDesc_state_and_cost ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
      d.cfg.descFieldBits, d.cfg.sc.w, d.j + 1⟩ s).1] at *
    try rw [(readLevelDesc_state_and_cost ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
      d.cfg.descFieldBits, d.cfg.sc.w, d.j - 1⟩ s).1] at *
    try rw [Nat.shiftLeft_eq]
    try rw [one_mul]
    dsimp only [Fits] at *
    first
      | exact hrm_p
      | exact hnx_p
      | exact levelDescAccessPre_of_le hrm_p.1 (Nat.sub_le _ _)
      | exact hbc_p
      | exact hfbc
      | omega

/-- Canonical `PrepRouteNodeSlicePre` and `Memory.FramedTriple` specification (`cost ≤ 192`,
read-only `∅`) for `prepRouteNodeSliceProg` against `LevelDescTableRep`. -/
theorem prepRouteNodeSlice_spec {P : TreeSchedule}
    {streamBase clmulBase scratchBase n_clmul w totalBits : ℕ}
    {d : RouteSliceStepArgs} {s : Memory.State}
    (hsc_eq : d.cfg.sc = mkCanonicalScalars P w streamBase clmulBase scratchBase n_clmul)
    (hfb_w : d.cfg.descFieldBits ≤ w)
    (halt_eq : d.useAlt ≠ 0 → d.cfg.altSeedRegionOff = altSeedRegionOffOf P)
    (hdesc_rep : LevelDescTableRep P (canonicalLayoutOffsets P) streamBase
      d.cfg.descBaseOff d.cfg.descFieldBits w n_clmul s.mem)
    (hdesc_bd : d.cfg.descBaseOff + (P.depth + 1) * (24 * d.cfg.descFieldBits) ≤ totalBits)
    (hfit_tb : Fits w totalBits)
    (hfr : streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (h1j : 1 ≤ d.j) (hjd : d.j < P.depth) (hcur : d.curNode < P.numNodes d.j)
    (hid_w : P.idBits (d.j + 1) < w) :
    PrepRouteNodeSlicePre w d s ∧
    Memory.FramedTriple w s (prepRouteNodeSliceProg d) 192 ∅ fun res t =>
      t = s ∧
      res =
        { route :=
            { buf := ⟨w, streamBase, d.cfg.workSubtreeItemsOff, d.cfg.descFieldBits,
                6 * d.cfg.descFieldBits + 1⟩
              cnt := ⟨w, streamBase, d.cfg.workBucketCntOff, d.cfg.ptrBits, 2 ^ P.branchBits d.j⟩
              lo := d.lo
              len := d.lenR
              isLvlOne := if d.j = 1 then 1 else 0
              remPrev := if d.j = 1 then 0 else P.remBits (d.j - 1)
              baseChild := d.curNode * 2 ^ P.branchBits d.j
              branchBits := P.branchBits d.j
              maskBranch := 2 ^ P.branchBits d.j - 1
              idBitsSucc := P.idBits (d.j + 1)
              maskIdSucc := 2 ^ P.idBits (d.j + 1) - 1
              tp := mkIdTriParams P d.j w streamBase
                (seedNodeBitOff P d.useAlt d.j d.curNode) clmulBase scratchBase n_clmul
              rp := mkRouterEvalParams P d.j w streamBase
                (seedNodeBitOff P d.useAlt d.j d.curNode +
                  FeistelPerm.idCompressorSeedBits (P.idBits d.j) (P.idCompRightUniv d.j))
                clmulBase scratchBase n_clmul }
          tgtBitOff := d.cfg.workRadixArrOff
          ptrBits := d.cfg.ptrBits } := by
  have hw_eq : d.cfg.sc.w = w := congrArg SharedEvalScalars.w hsc_eq
  have hsb_eq : d.cfg.sc.streamBase = streamBase := congrArg SharedEvalScalars.streamBase hsc_eq
  obtain ⟨hfb_pos, hw5, hfit_id, hbb_w, hfbc, hres_pre, hres_eq, hres_ft, hnx_pre, hnx_res, hft_nx,
    hbs_pre, hbs_res⟩ := canonical_inner_setup hsc_eq hfb_w halt_eq hdesc_rep hdesc_bd hfit_tb hfr
    h1j hjd hcur
  refine ⟨⟨h1j, hres_pre, hnx_pre, by
    dsimp only
    rw [hres_eq, hnx_res]
    refine ⟨hbs_pre, ?_⟩
    dsimp only [mkCanonicalLevelDesc]
    rw [ite_eq_left hjd, ite_eq_left (by omega : 1 ≤ d.j + 1), ite_eq_left h1j]
    exact ⟨hbb_w, hid_w, hfbc, hfit_id⟩⟩, ?_⟩
  obtain ⟨hbd_pv, _⟩ := levelDesc_access_of_le hw_eq hfb_pos hfb_w hdesc_bd hfit_tb
    (hsb_eq.symm ▸ hfr) (show d.j - 1 ≤ P.depth by omega)
  dsimp only [prepRouteNodeSliceProg]
  change Memory.FramedTriple _ s _ (96 + (48 + (48 + 0))) ∅ _
  refine FramedTriple.call_eq hres_ft subset_rfl ?_
  refine FramedTriple.call_eq hft_nx subset_rfl ?_
  by_cases h1 : d.j = 1
  · rw [ite_eq_left h1, pure_bind]
    refine FramedTriple.call_eq (c₂ := 48) (buildStepCoord_framedTriple w _ s) subset_rfl ?_
    refine Memory.FramedTriple.pure ⟨rfl, ?_⟩
    dsimp only
    rw [hbs_res, hsc_eq]
    dsimp only [mkStepCoordParams, mkCanonicalScalars, mkCanonicalLevelDesc, mkIdTriParams,
      seedNodeBitOff]
    simp only [setRouterBitOff_mkRouterTemplate, ite_eq_left h1, ite_eq_left h1j, ite_eq_left hjd,
      ite_eq_left (by omega : 1 ≤ d.j + 1), Nat.shiftLeft_eq, one_mul]
  · rw [ite_eq_right h1]
    refine FramedTriple.call_eq (readLevelDesc_framedTriple (s := s)
      (loc := ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits, d.cfg.sc.w,
        d.j - 1⟩) hw_eq hfb_pos hbd_pv (by omega) (hsb_eq.symm ▸ hfr)) subset_rfl ?_
    rw [pure_bind]
    refine FramedTriple.call_eq (c₂ := 0) (buildStepCoord_framedTriple w _ s) subset_rfl ?_
    refine Memory.FramedTriple.pure ⟨rfl, ?_⟩
    dsimp only
    rw [hbs_res, show readLevelDescPure ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
        d.cfg.descFieldBits, d.cfg.sc.w, d.j - 1⟩ s.mem =
        mkCanonicalLevelDesc P (canonicalLayoutOffsets P) n_clmul (d.j - 1) from by
      rw [hw_eq, hsb_eq]
      exact hdesc_rep (d.j - 1) (by omega), hsc_eq]
    dsimp only [mkStepCoordParams, mkCanonicalScalars, mkCanonicalLevelDesc, mkIdTriParams,
      seedNodeBitOff]
    simp only [setRouterBitOff_mkRouterTemplate, ite_eq_right h1, ite_eq_left h1j, ite_eq_left hjd,
      ite_eq_left (by omega : 1 ≤ d.j + 1),
      ite_eq_left (show 1 ≤ d.j - 1 ∧ d.j - 1 < P.depth by omega), Nat.shiftLeft_eq, one_mul]

/-! ## Section 7: Non-Vacuity Witnesses -/

private example :
    let cfg : SubtreeLoopCfg := ⟨⟨16, 0, 0, 0, 1, 0, 0⟩, 2, 0, 8, 4, 8, 0, 0, 0, 0, 0⟩
    let rb : RadixScratchBases := ⟨0, 0, 0⟩
    let s : Memory.State := ⟨fun _ => 0, 48⟩
    PrepCompressLeafPre 16 ⟨cfg, 1, 0, 0, 1, 0⟩ s ∧
    Memory.FramedTriple 16 s (prepCompressLeafProg ⟨cfg, 1, 0, 0, 1, 0⟩) 144 ∅ (fun res t =>
      t = s ∧ res.lo = 0 ∧ res.len = 1 ∧ res.buf.stride = 49) ∧
    PrepNodeSeedLeafPre 16 ⟨cfg, rb, 1, 0, 0, 1, 1⟩ s ∧
    PrepNodeSeedInnerPre 16 ⟨cfg, rb, 1, 0, 0, 1, 0⟩ s ∧
    PrepRouteNodeSlicePre 16 ⟨cfg, 1, 0, 0, 1, 1⟩ s := by
  let cfg : SubtreeLoopCfg := ⟨⟨16, 0, 0, 0, 1, 0, 0⟩, 2, 0, 8, 4, 8, 0, 0, 0, 0, 0⟩
  let s : Memory.State := ⟨fun _ => 0, 48⟩
  let zd : LevelDesc := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  have hacc : ∀ ℓ ≤ 2, LevelDescAccessPre 16 ⟨0, 0, 8, 16, ℓ⟩ s := fun ℓ hℓ => by
    dsimp only [LevelDescAccessPre, Fits, s]
    exact ⟨576, rfl, by decide, by decide, by omega, by omega, by decide⟩
  have hzero : ∀ off, readBitsAt 0 off 8 16 s.mem = 0 := fun off => readBitSlice_zero rfl rfl
  have hrp_zero : ∀ ℓ, readLevelDescPure ⟨0, 0, 8, 16, ℓ⟩ s.mem = zd := fun ℓ => by
    simp only [readLevelDescPure, zd, hzero]
  have hrd_zero : ∀ ℓ,
      (Memory.spec 0).clientResult s (readLevelDescGenProg ⟨0, 0, 8, 16, ℓ⟩) = zd := fun ℓ =>
    let ⟨_, _, hr⟩ := readLevelDesc_state_and_cost ⟨0, 0, 8, 16, ℓ⟩ s
    hr.trans (hrp_zero ℓ)
  have hres_eq : ∀ u, (Memory.spec 0).clientResult s (resolveSeedBaseProg ⟨cfg, 1, u⟩) =
      ⟨zd, if u = 0 then 0 else 4⟩ := fun u => by
    dsimp only [resolveSeedBaseProg, cfg]
    rw [StateTransitionSpec.clientResult_bind, (readLevelDesc_state_and_cost _ s).1, hrd_zero 1]
    by_cases hu : u = 0
    · rw [ite_eq_left hu, ite_eq_left hu, StateTransitionSpec.clientResult_pure]
    · rw [ite_eq_right hu, ite_eq_right hu, StateTransitionSpec.clientResult_bind, hrd_zero 0,
        StateTransitionSpec.clientResult_pure, Nat.sub_self, Nat.add_zero]
  have hsb0 : ResolveSeedBasePre 16 ⟨cfg, 1, 0⟩ s := ⟨hacc 1 (by decide), fun h => absurd rfl h⟩
  have hsb1 : ResolveSeedBasePre 16 ⟨cfg, 1, 1⟩ s := ⟨hacc 1 (by decide), fun _ => by
    dsimp only [cfg]
    rw [hrd_zero 1, hrd_zero 0]
    exact ⟨le_rfl, by decide⟩⟩
  have hft_cl : Memory.FramedTriple 16 s (prepCompressLeafProg ⟨cfg, 1, 0, 0, 1, 0⟩) 144 ∅
      (fun res t => t = s ∧ res.lo = 0 ∧ res.len = 1 ∧ res.buf.stride = 49) := by
    have hrd_ft : ∀ ℓ ≤ 1, Memory.FramedTriple 16 s (readLevelDescGenProg ⟨0, 0, 8, 16, ℓ⟩) 48 ∅
        fun d t => d = zd ∧ t = s := fun ℓ hℓ =>
      (readLevelDesc_framedTriple (totalBits := 576) rfl (show 0 < 8 by decide)
        (show 0 + (ℓ + 1) * (24 * 8) ≤ 576 by omega) (show 0 < 16 by decide)
        (show 0 + packedWords 576 1 16 ≤ 48 by decide)).mono le_rfl
        fun _ _ ⟨hd, ht⟩ => ⟨hd.trans (hrp_zero ℓ), ht⟩
    have hres_ft0 : Memory.FramedTriple 16 s (resolveSeedBaseProg ⟨cfg, 1, 0⟩) 96 ∅
        fun r t => r = ⟨zd, 0⟩ ∧ t = s := by
      dsimp only [resolveSeedBaseProg, cfg]
      refine FramedTriple.call_eq (c₂ := 48) (hrd_ft 1 le_rfl) subset_rfl ?_
      rw [ite_eq_left rfl]
      exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
    dsimp only [prepCompressLeafProg]
    refine FramedTriple.call_eq (c₂ := 48) hres_ft0 subset_rfl ?_
    refine FramedTriple.call_eq (c₂ := 0) (hrd_ft 0 (by decide)) subset_rfl ?_
    exact Memory.FramedTriple.pure ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨⟨le_rfl, hsb0, ?_⟩, hft_cl, ⟨hsb1, by decide, ?_⟩, ⟨hsb0, hacc 2 le_rfl, by decide, ?_⟩,
    ⟨le_rfl, hsb1, hacc 2 le_rfl, ?_⟩⟩
  · dsimp only
    rw [hres_eq 0]
    decide
  · dsimp only
    rw [hres_eq 1]
    exact ⟨by decide, by decide, by decide⟩
  · dsimp only [cfg]
    rw [hres_eq 0, hrd_zero 2]
    exact ⟨⟨by decide, fun h => absurd h (by decide)⟩, by decide, by decide, by decide, by decide⟩
  · dsimp only [cfg]
    rw [hres_eq 1, hrd_zero 2]
    exact ⟨⟨by decide, fun h => absurd h (by decide)⟩, by decide, by decide, by decide, by decide⟩

private example :
    ∃ (U V n R w : ℕ) (h : ValidRegime U V n R 1 1 1 1),
      let P := canonicalSchedule h
      let cfg := toSubtreeLoopCfg (canonicalTreeLayout h w 0)
      let rb : RadixScratchBases := ⟨0, 0, 0⟩
      ∀ s : Memory.State,
        cfg.sc.streamBase + packedWords (layoutTotalBits h) 1 w ≤ s.frontier →
        LevelDescTableRep P (canonicalLayoutOffsets P) cfg.sc.streamBase cfg.descBaseOff
            cfg.descFieldBits w P.cap s.mem →
        PrepCompressLeafPre w ⟨cfg, P.depth, 0, 0, 1, 0⟩ s ∧
        PrepNodeSeedLeafPre w ⟨cfg, rb, P.depth, 0, 0, 1, 1⟩ s ∧
        PrepNodeSeedInnerPre w ⟨cfg, rb, 1, 0, 0, 1, 0⟩ s ∧
        PrepRouteNodeSlicePre w ⟨cfg, 1, 0, 0, 1, 1⟩ s := by
  let L := thresholdLogN 1 1
  let w := 2 * L
  have hL4 : 4 ≤ L := ValidRegime.four_le_thresholdLogN 1 1
  have h2L : 2 ≤ 2 ^ L := (by decide : 2 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right Nat.two_pos hL4)
  have hU_eq : (2 ^ L) ^ (1 + 1) = (2 ^ (2 * L)) ^ 1 :=
    (Nat.pow_mul 2 L 2).symm.trans ((congrArg (2 ^ ·) (Nat.mul_comm L 2)).trans (pow_one _).symm)
  have h : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1 :=
    ⟨le_rfl, le_rfl, le_rfl, by decide, le_rfl, hU_eq.le, hU_eq.symm.le, Nat.two_pow_pos L, le_rfl,
      Nat.le_mul_of_pos_right _ (Nat.log_pos Nat.one_lt_two h2L)⟩
  let P := canonicalSchedule h
  let tb := layoutTotalBits h
  let cfg := toSubtreeLoopCfg (canonicalTreeLayout h w 0)
  have hfb := canonical_descFieldBits_bounds h (le_refl (2 ^ (2 * L)))
  obtain ⟨_, hfit_tb, _⟩ := fits_layoutTotalBits_and_space h (w := w) le_rfl
    (h2L.trans (Nat.pow_le_pow_right Nat.two_pos (by omega)))
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hreg := seedRegion_le_waitRegion P
  have hfb_lt : forestBitOffOf P < tb := forestBitOff_lt_layoutTotalBits h
  have hitem_le : 6 * descFieldBits P + 1 ≤ workMaxSubtreeItems P * (6 * descFieldBits P + 1) :=
    Nat.le_mul_of_pos_left _ ((P.nFloor_pos 1 h1d).trans
      ((P.nHigh_one.symm ▸ Nat.le_add_right _ _).trans (nHigh_le_workMax P le_rfl h1d)))
  have hfb_eq : descFieldBits P = w :=
    (congrArg (Nat.clog 2) (canonicalSchedule_univ h)).trans (Nat.clog_pow _ _ Nat.one_lt_two)
  have hid_lt : ∀ j, 1 ≤ j → j ≤ P.depth → P.idBits j < w := fun j h1 hj =>
    (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp ((Nat.le_mul_of_pos_left _ Nat.two_pos).trans_lt
      (canonical_idBits_le_descFieldBits h h1 hj).1)
  have hid_le1 : ∀ j, 1 ≤ j → j ≤ P.depth → P.idBits j ≤ P.idBits 1 := fun j h1 hj => by
    induction j, h1 using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      exact ((Nat.le_add_left _ _).trans
        (P.idBits_step_le m hm (Nat.lt_of_succ_le hj))).trans (ih (Nat.le_of_succ_le hj))
  dsimp only [forestBitOffOf, workRKeysOffOf, workRootOverflowSlotsOffOf, workRootOverflowCntOffOf,
    workBridgeSeedOffOf, workRootPrefOffOf, workBucketCntOffOf, tb] at hfb_lt
  have hfit_it : Fits w (workSubtreeItemsOffOf P + 0 * (6 * descFieldBits P + 1)) :=
    Fits.of_le hfit_tb (by omega)
  dsimp only [workSubtreeItemsOffOf, workRadixCntOffOf, workRadixTmpOffOf, maxRadBitsOf] at hfb_lt
  have hdesc_bd : descBaseOffOf P + (P.depth + 1) * (24 * descFieldBits P) ≤ tb := by
    dsimp only [tb]
    omega
  have hrad_lt : ∀ j, 1 ≤ j → j ≤ P.depth → (P.idBits j + 3) / 4 < w := fun j h1 hj =>
    Nat.div_lt_of_lt_mul ((Nat.add_lt_add_right (hid_lt j h1 hj) 3).trans_le (by omega))
  have hfit_rc : ∀ j, 1 ≤ j → j ≤ P.depth → Fits w (2 ^ ((P.idBits j + 3) / 4) * ptrBitsOf P + w) :=
    fun j h1 hj => Fits.of_le hfit_tb (by
      have := Nat.mul_le_mul_right (ptrBitsOf P) (Nat.pow_le_pow_right Nat.two_pos
        (Nat.div_le_div_right (c := 4) (Nat.add_le_add_right (hid_le1 j h1 hj) 3)))
      omega)
  refine ⟨2 ^ (2 * L), 2, 2 ^ L, 2 ^ L, w, h, fun s hfr hrep => ⟨
    (prepCompressLeaf_spec (P := P) (w := w) (d := ⟨cfg, P.depth, 0, 0, 1, 0⟩) rfl rfl hfb.2
      (fun h0 => absurd rfl h0) hrep hdesc_bd hfit_tb hfr P.two_le_depth le_rfl
      (P.numNodes_pos P.depth)).1,
    (prepNodeSeedLeaf_spec (P := P) (w := w) (d := ⟨cfg, ⟨0, 0, 0⟩, P.depth, 0, 0, 1, 1⟩) rfl rfl
      hfb.2 (fun _ => rfl) hrep hdesc_bd hfit_tb hfr h1d le_rfl (P.numNodes_pos P.depth) hfit_it
      (hrad_lt P.depth h1d le_rfl) (hfit_rc P.depth h1d le_rfl)).1,
    (prepNodeSeedInner_spec (P := P) (w := w) (d := ⟨cfg, ⟨0, 0, 0⟩, 1, 0, 0, 1, 0⟩) rfl hfb.2
      (fun h0 => absurd rfl h0) hrep hdesc_bd hfit_tb hfr le_rfl P.two_le_depth (P.numNodes_pos 1)
      hfit_it (hrad_lt 1 le_rfl h1d) (hfit_rc 1 le_rfl h1d)).1,
    (prepRouteNodeSlice_spec (P := P) (w := w) (d := ⟨cfg, 1, 0, 0, 1, 1⟩) rfl hfb.2
      (fun _ => rfl) hrep hdesc_bd hfit_tb hfr le_rfl P.two_le_depth (P.numNodes_pos 1)
      (hid_lt 2 (by decide) P.two_le_depth)).1⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample
end
