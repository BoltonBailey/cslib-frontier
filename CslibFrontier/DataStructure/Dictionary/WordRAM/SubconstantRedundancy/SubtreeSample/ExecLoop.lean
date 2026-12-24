/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.ExecBranch
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UpdateSimp

/-!
# Compiled Top-Down Subtree Seed-Sampling Loop (`SubtreeSample.ExecLoop`)

Original formalization infrastructure toward `#5349` (Algorithm 4 in [LiLiangYuZhou2024],
[arXiv:2310.20536v1, Section 5.5](https://arxiv.org/html/2310.20536v1#S5)). Assembles the four
compiled `Code .standard` step blocks of `SubtreeSample.ExecBranch` into the full width-free
(`¬ReadsWidth`) top-down subtree seed-sampling loop over levels `lvl0 .. P.depth`, realizing the
exact joint density `subtreeSeedDensity` from `SubtreeSample.LoopDensity`:

1. **Row-step Markov kernel (`§1`)**: `subtreeRowStepLaw` and `foldStepPMF_subtreeRowStepLaw_eq`,
   combining `foldStepPMF_succ_right` with `partialSubtreeDensity_base` and
   `partialSubtreeDensity_step`.
2. **Loop code combinators (`§2`)**: private structured `Code .standard` combinators for one
   subtree node, one subtree level, and the full `lvl0 .. depth` loop.
3. **Loop assembly and top-level emitter (`§3–§4`)**: private per-layer step lemmas (combining
   `canonical_scanSlice_step` with `canonical_innerBranchPos` / `canonical_innerBranchNeg`, running
   `emitSpanCode`, `execCodeDist_loop_for_law`, and `finishOuterStep_inv` across one level, and
   iterating `OuterLoopInv` with law `subtreeRowStepLaw` across `lvl0 .. depth`), together with
   `SampleSubtreeSeedsPre` (deriving `c.len ≤ workMaxSubtreeItems P` from
   `ancestorsGood_invariants` and `nHigh_le_workMax`, and requiring only a single
   `RadixScratchValid` placement at `(c.lvl0, c.len)`), `SampleSubtreeSeedsPost`, and
   `exists_sampleSubtreeSeeds_code` with expected cost at most
   `cTot * ∑ j ∈ Finset.Icc c.lvl0 P.depth, subtreeCount P c.lvl0 j * subtreeNodeCost P j`
   (expressed in terms of the per-level schedule unit `subtreeNodeCost`, matching `ExecSteps` and
   `ExecBranch`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.subtreeRowStepLaw`:
  single-level Markov kernel resampling all subtree nodes at level `j` via `subtreeNodeStepLaw` and
  `replaceSeedRow`.
* `SampleSubtreeSeedsPre`, `SampleSubtreeSeedsPost`: precondition and per-outcome postcondition
  bundles for `exists_sampleSubtreeSeeds_code`.

## Main results

* `foldStepPMF_subtreeRowStepLaw_eq`: folding `subtreeRowStepLaw` for `k` steps from `lvl0`
  (`lvl0 + k ≤ depth + 1`) equals `partialSubtreeDensity` at `lvl0 + k`.
* `exists_sampleSubtreeSeeds_code`: existence of a parameter-free, width-free (`¬ReadsWidth`)
  `Code .standard` emitter sampling all subtree seeds in `lvl0 .. depth` with exact density
  `subtreeSeedDensity` and per-outcome `SampleSubtreeSeedsPost`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open TreeSchedule (SeedAssignment)
open scoped ENNReal

/-! ## Section 1: Row-Step Markov Kernel -/

/-- Single-level Markov kernel replacing the subtree slice
`[subtreeBase P lvl0 u₀.val j, + subtreeCount P lvl0 j)` of `s.seed j` using `foldStepPMF` of
`subtreeNodeStepLaw` when `j ≤ P.depth`, and returning `s` unchanged otherwise. -/
@[expose] noncomputable def subtreeRowStepLaw (P : TreeSchedule) (hcr : P.ConcentrationReady)
    (S : Finset (Fin P.paddedUniv)) (lvl0 : ℕ) (u₀ : Fin (P.numNodes lvl0))
    (j : ℕ) (s : P.SeedAssignment) : PMF P.SeedAssignment :=
  if hjd : j ≤ P.depth then
    (foldStepPMF (subtreeNodeStepLaw P hcr S hjd s (subtreeBase P lvl0 u₀.val j))
      0 (subtreeCount P lvl0 j) (s.seed j hjd)).map (replaceSeedRow s j)
  else PMF.pure s

/-- Folding `subtreeRowStepLaw` for `k` levels starting at `lvl0` (`lvl0 + k ≤ P.depth + 1`)
produces the exact `partialSubtreeDensity` up to `lvl0 + k`. -/
theorem foldStepPMF_subtreeRowStepLaw_eq {P : TreeSchedule}
    (hcr : P.ConcentrationReady) (S : Finset (Fin P.paddedUniv))
    {lvl0 : ℕ} (u₀ : Fin (P.numNodes lvl0)) (seeds₀ : P.SeedAssignment) :
    ∀ (k : ℕ), lvl0 + k ≤ P.depth + 1 → ∀ (g : P.SeedAssignment),
      foldStepPMF (subtreeRowStepLaw P hcr S lvl0 u₀) lvl0 k seeds₀ g =
        partialSubtreeDensity P hcr S lvl0 u₀ (lvl0 + k) seeds₀ g
  | 0, _, g => by
    rw [foldStepPMF_zero, Nat.add_zero]
    exact (partialSubtreeDensity_base P hcr S lvl0 u₀ seeds₀ g).symm
  | k + 1, hk, g => by
    have hjd : lvl0 + k ≤ P.depth := by omega
    rw [foldStepPMF_succ_right, show lvl0 + (k + 1) = (lvl0 + k) + 1 by omega]
    exact partialSubtreeDensity_step hcr S (Nat.le_add_right lvl0 k) hjd u₀ seeds₀
      (foldStepPMF_subtreeRowStepLaw_eq hcr S u₀ seeds₀ k (by omega))
      (subtreeRowStepLaw P hcr S lvl0 u₀ (lvl0 + k))
      (fun _ _ => by
        dsimp only [subtreeRowStepLaw]
        rw [dite_eq_left hjd]
        rfl) g

/-! ## Section 2: Structured `Code .standard` Loop Combinators -/

/-- One inner-loop node step: compute `rCurNode := rBaseJ + rR`, run `scanCode`, then branch on
`rIsInner = r1` between `posCode` (inner level) and `negCode` (leaf level). -/
private def innerNodeStepCode {r : ℕ}
    (r1 rIsInner rBaseJ rR rCurNode : Fin r)
    (scanCode posCode negCode : Code .standard r) : Code .standard r :=
  .seq (.seq (.op (.bin .add rCurNode rBaseJ rR)) scanCode)
    (.branch (.eq rIsInner r1) posCode negCode)

/-- One outer-loop level step: run `spanCode`, zero `rR` and `rLo`, loop `innerBody` while
`rR < rSubCnt`, and increment `rJ := rJ + r1`. -/
private def outerLevelStepCode {r : ℕ}
    (r1 rJ rSubCnt rR rLo : Fin r)
    (spanCode innerBody : Code .standard r) : Code .standard r :=
  .seq spanCode
    (.seq (.op (.const rR 0))
      (.seq (.op (.const rLo 0))
        (.seq (.loop (.lt rR rSubCnt) innerBody)
          (.op (.bin .add rJ rJ r1)))))

/-- Top-level subtree loop: load `r1 := 1`, `rDepth1 := rDepth + r1`, and `rJ := rLvl0`, then loop
`outerBody` while `rJ < rDepth1`. -/
private def topSubtreeLoopCode {r : ℕ}
    (r1 rDepth rDepth1 rLvl0 rJ : Fin r)
    (outerBody : Code .standard r) : Code .standard r :=
  .seq (.op (.const r1 1))
    (.seq (.op (.bin .add rDepth1 rDepth r1))
      (.seq (.op (.copy rJ rLvl0))
        (.loop (.lt rJ rDepth1) outerBody)))

/-! ## Section 3: Inner-Node and Outer-Level Step Theorems -/

section

variable {U V n R p_min q_min p_max q_max : ℕ}
variable {h : ValidRegime U V n R p_min q_min p_max q_max}

/-- Executes `innerNodeStepCode` on subtree node `baseJ + rIdx` at level `j` (`1 ≤ j ≤ depth`),
combining `canonical_scanSlice_step` with `canonical_innerBranchPos` (when `j < depth`) or
`canonical_innerBranchNeg` (when `j = depth`). -/
private theorem canonical_innerNode_step
    {r wBuf nSub nChk nPi nPl nNs nPr nRt nPc nCl : ℕ}
    {cChk cPi cPl cNs cPr cRt cPc cCl j rIdx : ℕ}
    (c : SubtreeLoopCtx h) {rsBases : RadixScratchBases} {frontier : Fin r}
    {src : Fin (WordEncoding.width SubtreeSampleInput) → Fin r}
    {tmp : Fin (12 + wBuf + nSub) → Fin r} {x zLv z : Data r} {σ₀ : Equiv.Perm (Fin c.len)}
    (hpre : SubtreeBranchPre c rsBases frontier src x)
    (hlen_max : c.len ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hdesc : LevelDescTableRep (canonicalSchedule h)
      (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h c.w c.base).mm.streamBase
      (canonicalTreeLayout h c.w c.base).dfs.descBaseOff
      (canonicalTreeLayout h c.w c.base).dfs.descFieldBits c.w
      (canonicalSchedule h).cap x.mem)
    (hreg : LoopRegLayout frontier src tmp)
    (h0j : c.lvl0 ≤ j) (h1j : 1 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    (hr_lt : rIdx < subtreeCount (canonicalSchedule h) c.lvl0 j)
    (hwBuf : 62 ≤ wBuf) (hsChk : nChk + 1 ≤ nSub) (hsPi : nPi + 1 ≤ nSub)
    (hsPl : nPl + 1 ≤ nSub) (hsNs : nNs + 2 ≤ nSub) (hsPr : nPr + 1 ≤ nSub)
    (hsRt : nRt + 1 ≤ nSub) (hsPc : nPc + 1 ≤ nSub) (hsCl : nCl + 2 ≤ nSub)
    {emitChk emitPI emitPL emitNS emitPR emitRt emitPC emitCL}
    (hChk : Realizes.Spec .exact checkItemNodeEqProg WordEncoding.encode WordEncoding.encode
      CheckItemNodeEqPre (fun _ _ => 0) nChk cChk emitChk)
    (hPI : Realizes.Spec .standard prepNodeSeedInnerProg WordEncoding.encode WordEncoding.encode
      PrepNodeSeedInnerPre (fun _ _ => 0) nPi cPi emitPI)
    (hPL : Realizes.Spec .standard prepNodeSeedLeafProg WordEncoding.encode WordEncoding.encode
      PrepNodeSeedLeafPre (fun _ _ => 0) nPl cPl emitPL)
    (hNS : EmitNodeSeedSpec nNs cNs emitNS)
    (hPR : Realizes.Spec .standard prepRouteNodeSliceProg WordEncoding.encode WordEncoding.encode
      PrepRouteNodeSlicePre (fun _ _ => 0) nPr cPr emitPR)
    (hRt : Realizes.Spec .standard routeNodeSliceGenProg WordEncoding.encode WordEncoding.encode
      RouteNodeSlicePre (fun _ _ => 0) nRt cRt emitRt)
    (hPC : Realizes.Spec .standard prepCompressLeafProg WordEncoding.encode WordEncoding.encode
      PrepCompressLeafPre (fun _ _ => 0) nPc cPc emitPC)
    (hCL : Realizes.Spec .standard compressLeafLoopProg WordEncoding.encode WordEncoding.encode
      CompressLeafLoopPre (fun _ _ => 0) nCl cCl emitCL)
    (hmono : ∀ k₁ k₂ : Fin c.len, k₁.val ≤ k₂.val →
      ((c.seeds zLv.mem).nodeAt j hjd (c.origKey (σ₀ k₁))).val ≤
        ((c.seeds zLv.mem).nodeAt j hjd (c.origKey (σ₀ k₂))).val)
    (htup_lv : EntryTupInv c hjd σ₀ zLv.mem)
    (hInv : InnerLoopInv c frontier (by omega) tmp x zLv σ₀ hjd rIdx z)
    (hslice : SliceItemsProps c hjd rIdx
      ((Nat.add_lt_add_left hr_lt _).trans_le (subtreeBase_add_count_le _ h0j c.u₀))
      σ₀ zLv.mem z.mem)
    (hrs : RadixScratchValid h c.w c.base j
      (c.levelCut zLv.mem σ₀ hjd (rIdx + 1) - c.levelCut zLv.mem σ₀ hjd rIdx)
      (x.regs frontier) rsBases)
    (hmod : subtreeStepModSet h c.w c.base ∪
      (canonicalRadixSortEnv (canonicalSchedule h) c.w j
        (c.levelCut zLv.mem σ₀ hjd (rIdx + 1) - c.levelCut zLv.mem σ₀ hjd rIdx)
        rsBases).workReg ⊆ c.modSet) :
    ∃ μ : PMF (Data r),
      InnerBranchPost c hjd rIdx frontier (by omega) tmp x zLv z z σ₀
        (innerNodeStepCode (tmp ⟨0, by omega⟩) (tmp ⟨5, by omega⟩) (tmp ⟨3, by omega⟩)
          (tmp ⟨6, by omega⟩) (tmp ⟨7, by omega⟩)
          (emitScanCode emitChk hsChk frontier src tmp)
          (emitInnerBranchPosCode emitPI emitNS emitPR emitRt hwBuf hsPi hsNs hsPr hsRt
            frontier src tmp)
          (emitInnerBranchNegCode emitPL emitNS emitPC emitCL hwBuf hsPl hsNs hsPc hsCl
            frontier src tmp))
        ((9 * cChk + 145 * cPi + 97 * cPl + 744 * cNs +
          193 * cPr + 379 * cRt + 145 * cPc + 29 * cCl + 23) *
          subtreeNodeCost (canonicalSchedule h) j) μ := by
  let P := canonicalSchedule h
  have hcur := (Nat.add_lt_add_left hr_lt _).trans_le (subtreeBase_add_count_le P h0j c.u₀)
  obtain ⟨zSc, hexSc, hzs_mem, hzs_regs⟩ := canonical_scanSlice_step c hpre hlen_max hreg hjd hcur
    hChk hsChk hmono htup_lv hInv
  have hF1 : 1 ≤ P.nFloor j := P.nFloor_pos j hjd
  have hFB : P.nFloor j ≤ subtreeNodeCost P j := nFloor_le_subtreeNodeCost P j
  have hlen2 : c.levelCut zLv.mem σ₀ hjd (rIdx + 1) - c.levelCut zLv.mem σ₀ hjd rIdx ≤
      2 * P.nFloor j := hslice.le_nHigh.trans (P.nHigh_le_two_mul_nFloor hjd)
  have hcost (kBr d : ℕ) (hd : d ≤ 2)
      (hk : kBr ≤ 145 * cPi + 97 * cPl + 744 * cNs +
        193 * cPr + 379 * cRt + 145 * cPc + 29 * cCl + 10) :
      (((cChk * 3 + 3) * (c.levelCut zLv.mem σ₀ hjd (rIdx + 1) -
          c.levelCut zLv.mem σ₀ hjd rIdx + 1) + 2 : ℕ) : ℝ≥0∞) +
        (((kBr * subtreeNodeCost P j : ℕ) : ℝ≥0∞) + (d : ℝ≥0∞)) ≤
        (((9 * cChk + 145 * cPi + 97 * cPl + 744 * cNs +
          193 * cPr + 379 * cRt + 145 * cPc + 29 * cCl + 23) *
          subtreeNodeCost P j : ℕ) : ℝ≥0∞) := by
    rw [← Nat.cast_add, ← Nat.cast_add]
    have h1 := Nat.mul_le_mul_right (subtreeNodeCost P j) hk
    have h2 := Nat.mul_le_mul_left (cChk * 3 + 3)
      (show c.levelCut zLv.mem σ₀ hjd (rIdx + 1) - c.levelCut zLv.mem σ₀ hjd rIdx + 1 ≤
        3 * subtreeNodeCost P j by omega)
    exact Nat.cast_le.mpr (by nlinarith only [h1, h2, hF1, hFB, hd])
  by_cases hlt : j < P.depth
  · have hc : (Cond.eq (tmp ⟨5, by omega⟩) (tmp ⟨0, by omega⟩)).Holds zSc := by
      rw [Cond.holds_eq, hzs_regs.r_isInner, ite_eq_left hlt, hzs_regs.r_one]
    obtain ⟨μ, hp⟩ := canonical_innerBranchPos c hpre hlen_max hdesc hreg h0j h1j hlt hr_lt
      hwBuf hsPi hsNs hsPr hsRt hPI hNS hPR hRt htup_lv hInv hslice hrs hmod hzs_mem hzs_regs
    refine ⟨μ, ((ExecCodeDist.of_execWithin hexSc).seq_pure
      (ExecCodeDist.branch_pos hc hp.exec)).mono ?_, hp.law, hp.supp⟩
    simpa only [Nat.cast_one] using
      hcost (145 * cPi + 744 * cNs + 193 * cPr + 379 * cRt + 10) 1 (by decide) (by omega)
  · obtain rfl : j = P.depth := Nat.le_antisymm hjd (Nat.le_of_not_lt hlt)
    have hc : ¬ (Cond.eq (tmp ⟨5, by omega⟩) (tmp ⟨0, by omega⟩)).Holds zSc := by
      rw [Cond.holds_eq, hzs_regs.r_isInner, ite_eq_right hlt, hzs_regs.r_one]
      exact Nat.zero_ne_one
    obtain ⟨μ, hp⟩ := canonical_innerBranchNeg c hpre hlen_max hdesc hreg h0j hr_lt
      hwBuf hsPl hsNs hsPc hsCl hPL hNS hPC hCL hmono htup_lv hInv hslice hrs hmod hzs_mem hzs_regs
    refine ⟨μ, ((ExecCodeDist.of_execWithin hexSc).seq_pure
      (ExecCodeDist.branch_neg hc hp.exec)).mono ?_, hp.law, hp.supp⟩
    simpa only [Nat.cast_ofNat] using
      hcost (97 * cPl + 744 * cNs + 145 * cPc + 29 * cCl + 10) 2 le_rfl (by omega)

/-- Executes `outerLevelStepCode` across level `j` (`c.lvl0 ≤ j ≤ depth`) for any `innerBody`
meeting `InnerBranchPost` with per-node budget `cNode * subtreeNodeCost P j`, advancing
`OuterLoopInv` from `j` to `j + 1` with exact output law `subtreeRowStepLaw`. -/
private theorem canonical_outerLevel_step {r wBuf nSub nSp cSp cNode j : ℕ}
    (c : SubtreeLoopCtx h) {rsBases : RadixScratchBases} {frontier : Fin r}
    {src : Fin (WordEncoding.width SubtreeSampleInput) → Fin r}
    {tmp : Fin (12 + wBuf + nSub) → Fin r} {x zLv : Data r}
    {innerBody : Code .standard r} {emitSp}
    (hpre : SubtreeBranchPre c rsBases frontier src x)
    (hdesc : LevelDescTableRep (canonicalSchedule h)
      (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h c.w c.base).mm.streamBase
      (canonicalTreeLayout h c.w c.base).dfs.descBaseOff
      (canonicalTreeLayout h c.w c.base).dfs.descFieldBits c.w
      (canonicalSchedule h).cap x.mem)
    (hreg : LoopRegLayout frontier src tmp)
    (h0j : c.lvl0 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    (hSp : Realizes.Spec .standard readSubtreeLevelSpanProg WordEncoding.encode WordEncoding.encode
      ReadSubtreeLevelSpanPre (fun _ _ => 0) nSp cSp emitSp)
    (hsSp : nSp + 1 ≤ nSub)
    (himg₀ : Finset.univ.image c.origKey =
      (c.seeds x.mem).activeAt c.S c.lvl0 (h0j.trans hjd) c.u₀)
    (hOuter : OuterLoopInv c frontier (by omega) tmp x j zLv)
    (hinner : ∀ (σ₀ : Equiv.Perm (Fin c.len)),
      (∀ k₁ k₂ : Fin c.len, k₁.val ≤ k₂.val →
        ((c.seeds zLv.mem).nodeAt j hjd (c.origKey (σ₀ k₁))).val ≤
          ((c.seeds zLv.mem).nodeAt j hjd (c.origKey (σ₀ k₂))).val) →
      EntryTupInv c hjd σ₀ zLv.mem →
      ∀ rIdx < subtreeCount (canonicalSchedule h) c.lvl0 j, ∀ z : Data r,
        InnerLoopInv c frontier (by omega) tmp x zLv σ₀ hjd rIdx z →
        ∃ μ : PMF (Data r),
          InnerBranchPost c hjd rIdx frontier (by omega) tmp x zLv z z σ₀ innerBody
            (cNode * subtreeNodeCost (canonicalSchedule h) j) μ) :
    let P := canonicalSchedule h
    ∃ μLv : PMF (Data r),
      ExecCodeDist c.w
        (outerLevelStepCode (tmp ⟨0, by omega⟩) (tmp ⟨2, by omega⟩) (tmp ⟨4, by omega⟩)
          (tmp ⟨6, by omega⟩) (tmp ⟨8, by omega⟩)
          (emitSpanCode emitSp hsSp frontier src tmp) innerBody)
        zLv μLv
        (((cNode + 97 * cSp + 7) *
          (subtreeCount P c.lvl0 j * subtreeNodeCost P j) : ℕ) : ℝ≥0∞) ∧
      μLv.map (fun y => c.seeds y.mem) =
        subtreeRowStepLaw P (canonicalSchedule_concentrationReady h)
          c.S c.lvl0 c.u₀ j (c.seeds zLv.mem) ∧
      ∀ y ∈ μLv.support, OuterLoopInv c frontier (by omega) tmp x (j + 1) y := by
  intro P
  obtain ⟨σ₀, hbuf⟩ := hOuter.buf
  rw [dite_eq_left hjd] at hbuf
  obtain ⟨hmono, htup⟩ := hbuf
  obtain ⟨zSp, hexSp, hmemSp, hcut, hI0⟩ :=
    canonical_outerSpan_step c hpre hdesc hreg h0j hjd hSp hsSp σ₀ himg₀ hOuter
  set sc := subtreeCount P c.lvl0 j
  set B := subtreeNodeCost P j
  let zR0 := (zSp.set (tmp ⟨6, by omega⟩) 0).set (tmp ⟨8, by omega⟩) 0
  obtain ⟨μIn, hexIn, hlawIn, hsupIn⟩ := execCodeDist_loop_for_law
    (cond := .lt (tmp ⟨6, by omega⟩) (tmp ⟨4, by omega⟩)) (body := innerBody)
    (I := InnerLoopInv c frontier (by omega) tmp x zLv σ₀ hjd)
    (obs := fun z => (c.seeds z.mem).seed j hjd)
    (stepLaw := subtreeNodeStepLaw P (canonicalSchedule_concentrationReady h)
      c.S hjd (c.seeds zLv.mem) (subtreeBase P c.lvl0 c.u₀.val j))
    (T_step := fun _ => ((cNode * B : ℕ) : ℝ≥0∞)) (n := sc)
    (fun rIdx hr z hz =>
      let ⟨μ, hp⟩ := hinner σ₀ hmono htup rIdx hr z hz
      ⟨Cond.holds_lt.mpr (lt_of_eq_of_lt hz.regs.r_idx (hr.trans_eq hz.regs.r_subCnt.symm)),
        μ, hp.exec, hp.law, hp.supp⟩)
    (fun z hz hc => Nat.lt_irrefl _
      (lt_of_eq_of_lt hz.regs.r_idx.symm ((Cond.holds_lt.mp hc).trans_eq hz.regs.r_subCnt)))
    sc 0 (Nat.zero_add sc) zR0 hI0
  have hfit_j1 : Fits c.w (j + 1) := lt_of_le_of_lt (Nat.succ_le_succ hjd)
    (lt_of_eq_of_lt hOuter.r_depth1.symm (hOuter.bounded.1 (tmp ⟨1, by omega⟩)))
  have hexInc := hexIn.seq_const
    (c₂ := .op (.bin .add (tmp ⟨2, by omega⟩) (tmp ⟨2, by omega⟩) (tmp ⟨0, by omega⟩)))
    (μ₂ := fun y => PMF.pure (y.set (tmp ⟨2, by omega⟩) (j + 1)))
    (T₂ := fun _ => 1) (B₂ := 1)
    (fun y hy => ExecCodeDist.op (by
      rw [Op.eval_bin, (hsupIn y hy).regs.r_j, (hsupIn y hy).regs.r_one]
      exact Data.put_of_fits hfit_j1)) (fun _ _ => le_rfl)
  have hfit0 : Fits c.w 0 := Nat.two_pow_pos c.w
  have hexAll := (ExecCodeDist.of_execWithin hexSp).seq_pure
    ((ExecCodeDist.op (o := .const (tmp ⟨6, by omega⟩) 0) (Data.put_of_fits hfit0)).seq_pure
      ((ExecCodeDist.op (o := .const (tmp ⟨8, by omega⟩) 0) (Data.put_of_fits hfit0)).seq_pure
        hexInc))
  refine ⟨μIn.bind fun y => PMF.pure (y.set (tmp ⟨2, by omega⟩) (j + 1)),
    hexAll.mono ?_, ?_, fun y hy => ?_⟩
  · have hB1 : 1 ≤ B := (P.nFloor_pos j hjd).trans (nFloor_le_subtreeNodeCost P j)
    have hsb : 1 ≤ sc * B := Nat.mul_pos (Nat.two_pow_pos _) hB1
    have hnat : cSp * 97 + (1 + (1 + ((2 + sc * (cNode * B + 2)) + 1))) ≤
        (cNode + 97 * cSp + 7) * (sc * B) := by
      nlinarith only [hsb, Nat.le_mul_of_pos_right sc hB1,
        Nat.le_mul_of_pos_right (97 * cSp) hsb,
        show sc * (cNode * B + 2) = cNode * (sc * B) + 2 * sc by ring]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact_mod_cast hnat
  · have hrow0 : (c.seeds zR0.mem).seed j hjd = (c.seeds zLv.mem).seed j hjd :=
      congrArg (fun m => (c.seeds m).seed j hjd) hmemSp
    rw [subtreeRowStepLaw, PMF.map_bind, dite_eq_left hjd, ← hrow0, ← hlawIn, PMF.map_comp,
      ← PMF.bind_pure_comp]
    exact Cslib.Probability.PMF.bind_congr_on_support μIn _ _ fun y hy =>
      (PMF.pure_map (fun z => c.seeds z.mem) (y.set (tmp ⟨2, by omega⟩) (j + 1))).trans
        (congrArg PMF.pure ((replaceSeedRow_ext_iff hjd (hsupIn y hy).seed_ne _).mpr rfl))
  · supp_cases hy with ⟨yIn, hyIn, rfl⟩
    exact finishOuterStep_inv c h0j hjd (by omega) hreg.tmp_inj hreg.tmp_ne_fr
      hOuter hmono hcut (hsupIn yIn hyIn)

/-! ## Section 4: Top-Level Precondition, Postcondition, and Emitter Existence -/

/-- Precondition bundle for `exists_sampleSubtreeSeeds_code` on subtree context `c`, external
radix-sort scratch bases `rsBases`, and initial machine state `x`. The capacity bound
`c.len ≤ workMaxSubtreeItems P` is derived internally from `root_bounds`, `origKey_inj`,
`anc_good`, and `img_eq`. -/
structure SampleSubtreeSeedsPre {r : ℕ} (c : SubtreeLoopCtx h) (rsBases : RadixScratchBases)
    (frontier : Fin r) (src : Fin (WordEncoding.width SubtreeSampleInput) → Fin r)
    (x : Data r) : Prop extends SubtreeBranchPre c rsBases frontier src x where
  /-- The subtree root level is non-root (`1 ≤ c.lvl0`). -/
  lvl0_pos : 1 ≤ c.lvl0
  /-- The subtree root level does not exceed `P.depth`. -/
  lvl0_le : c.lvl0 ≤ (canonicalSchedule h).depth
  /-- Global active padded key set `c.S` satisfies the root load bounds. -/
  root_bounds : (canonicalSchedule h).nLow 0 ≤ c.S.card ∧ c.S.card ≤ (canonicalSchedule h).nHigh 0
  /-- Initial subtree-buffer keys are pairwise distinct. -/
  origKey_inj : Function.Injective c.origKey
  /-- All registers and memory cells of `x` are `c.w`-bit bounded. -/
  bounded : x.Bounded c.w
  /-- The shared Four-Russians `clmul` lookup table holds in `x.mem`. -/
  clmul : ClmulTabRep (canonicalTreeLayout h c.w c.base).dfs.sc.clmulBase
    (clmulChunkBits (canonicalSchedule h).cap) c.w x.mem
  /-- The canonical level-descriptor table holds in `x.mem`. -/
  desc : LevelDescTableRep (canonicalSchedule h)
    (canonicalLayoutOffsets (canonicalSchedule h))
    (canonicalTreeLayout h c.w c.base).mm.streamBase
    (canonicalTreeLayout h c.w c.base).dfs.descBaseOff
    (canonicalTreeLayout h c.w c.base).dfs.descFieldBits c.w
    (canonicalSchedule h).cap x.mem
  /-- External radix-sort scratch is valid at the root level `c.lvl0` and full length `c.len`. -/
  scratch : RadixScratchValid h c.w c.base c.lvl0 c.len (x.regs frontier) rsBases
  /-- `c.modSet` covers `subtreeStepModSet` and the root-level radix-sort working region. -/
  mod_sub : subtreeStepModSet h c.w c.base ∪
    (canonicalRadixSortEnv (canonicalSchedule h) c.w c.lvl0 c.len rsBases).workReg ⊆ c.modSet
  /-- Every strict ancestor of `(c.lvl0, c.u₀)` holds a good seed in `c.seeds x.mem`. -/
  anc_good : ∀ (i : ℕ) (hi : i < c.lvl0),
    (canonicalSchedule h).IsGoodNodeSeed i
      ((c.seeds x.mem).seed i (hi.le.trans lvl0_le) ((canonicalSchedule h).ancestorAt hi.le c.u₀))
      ((c.seeds x.mem).primSetAt c.S i (hi.le.trans lvl0_le)
        ((canonicalSchedule h).ancestorAt hi.le c.u₀))
  /-- `c.origKey` enumerates the active keys of `(c.lvl0, c.u₀)` under `c.seeds x.mem`. -/
  img_eq : Finset.univ.image c.origKey = (c.seeds x.mem).activeAt c.S c.lvl0 lvl0_le c.u₀
  /-- The subtree item buffer initially stores `c.origKey`'s level-`c.lvl0` primitive tuples. -/
  tup_eq : EntryTupInv c lvl0_le (Equiv.refl _) x.mem

/-- Per-outcome postcondition on each state `y ∈ μ.support` produced by
`exists_sampleSubtreeSeeds_code`. -/
structure SampleSubtreeSeedsPost {r nTmp : ℕ} (c : SubtreeLoopCtx h)
    (frontier : Fin r) (tmp : Fin nTmp → Fin r) (x y : Data r) : Prop where
  /-- All registers and memory cells of `y` remain `c.w`-bit bounded. -/
  bounded : y.Bounded c.w
  /-- The frontier register is unchanged from `x`. -/
  frontier_eq : y.regs frontier = x.regs frontier
  /-- Every register outside `frontier` and `Set.range tmp` is unchanged from `x`. -/
  regs_eq : ∀ i, i ≠ frontier → (∀ j', tmp j' ≠ i) → y.regs i = x.regs i
  /-- The shared Four-Russians `clmul` lookup table is preserved. -/
  clmul : ClmulTabRep (canonicalTreeLayout h c.w c.base).dfs.sc.clmulBase
    (clmulChunkBits (canonicalSchedule h).cap) c.w y.mem
  /-- The canonical level-descriptor table is preserved. -/
  desc : LevelDescTableRep (canonicalSchedule h)
    (canonicalLayoutOffsets (canonicalSchedule h))
    (canonicalTreeLayout h c.w c.base).mm.streamBase
    (canonicalTreeLayout h c.w c.base).dfs.descBaseOff
    (canonicalTreeLayout h c.w c.base).dfs.descFieldBits c.w
    (canonicalSchedule h).cap y.mem
  /-- Every allocated word below `x.regs frontier` outside `c.modSet` is unchanged from `x`. -/
  mem_frame : ∀ a < x.regs frontier, a ∉ c.modSet → y.mem a = x.mem a
  /-- Every bitstream bit outside the workspace and subtree seed slices matches `x.mem`. -/
  bit_frame : SubtreeBitFrame h c.w c.base c.lvl0 c.u₀ c.useAlt x.mem y.mem
  /-- Every seed outside the subtree of `(c.lvl0, c.u₀)` matches `c.seeds x.mem`. -/
  seed_off : ∀ (j : ℕ) (hj : j ≤ (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j)),
    ¬ (canonicalSchedule h).InSubtree c.lvl0 c.u₀ j v →
    (c.seeds y.mem).seed j hj v = (c.seeds x.mem).seed j hj v
  /-- Every node inside the subtree of `(c.lvl0, c.u₀)` holds a good seed for its `primSetAt`. -/
  seed_good : ∀ (j : ℕ) (hj : j ≤ (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j)),
    (canonicalSchedule h).InSubtree c.lvl0 c.u₀ j v →
    (canonicalSchedule h).IsGoodNodeSeed j ((c.seeds y.mem).seed j hj v)
      ((c.seeds y.mem).primSetAt c.S j hj v)
  /-- The subtree item buffer holds compressed `LeafTupAt` tuples sorted by leaf node index. -/
  buf : ∃ σ : Equiv.Perm (Fin c.len),
    Monotone (fun k : Fin c.len =>
      ((c.seeds y.mem).nodeAt (canonicalSchedule h).depth le_rfl (c.origKey (σ k))).val) ∧
    ∀ k : Fin c.len,
      LeafTupAt (c.seeds y.mem)
        (readItemTuple (canonicalItemBuf h c.w c.base) y.mem k.val)
        (c.origKey (σ k)) (c.origTags (σ k))

/-- Executes `topSubtreeLoopCode` across levels `c.lvl0 .. P.depth` for any `outerBody` advancing
`OuterLoopInv` from `j` to `j + 1` with law `subtreeRowStepLaw` and per-level budget
`cLvl * (subtreeCount P c.lvl0 j * subtreeNodeCost P j)`, yielding exact density
`subtreeSeedDensity` and per-outcome `SampleSubtreeSeedsPost`. -/
private theorem canonical_topSubtreeLoop_step {r nTmp cLvl : ℕ} (c : SubtreeLoopCtx h)
    {frontier rDepth rLvl0 : Fin r} (h3 : 3 ≤ nTmp) {tmp : Fin nTmp → Fin r}
    {x : Data r} {outerBody : Code .standard r}
    (htmp : Function.Injective tmp) (htf : ∀ j', tmp j' ≠ frontier)
    (hd_ne0 : rDepth ≠ tmp ⟨0, by omega⟩)
    (hl_ne0 : rLvl0 ≠ tmp ⟨0, by omega⟩) (hl_ne1 : rLvl0 ≠ tmp ⟨1, by omega⟩)
    (hU : U ≤ 2 ^ c.w) (hlvl0_d : c.lvl0 ≤ (canonicalSchedule h).depth)
    (hx_b : x.Bounded c.w)
    (hx_depth : x.regs rDepth = (canonicalSchedule h).depth) (hx_lvl0 : x.regs rLvl0 = c.lvl0)
    (hclmul : ClmulTabRep (canonicalTreeLayout h c.w c.base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) c.w x.mem)
    (hdesc : LevelDescTableRep (canonicalSchedule h)
      (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h c.w c.base).mm.streamBase
      (canonicalTreeLayout h c.w c.base).dfs.descBaseOff
      (canonicalTreeLayout h c.w c.base).dfs.descFieldBits c.w
      (canonicalSchedule h).cap x.mem)
    (himg₀ : Finset.univ.image c.origKey = (c.seeds x.mem).activeAt c.S c.lvl0 hlvl0_d c.u₀)
    (htup₀ : EntryTupInv c hlvl0_d (Equiv.refl _) x.mem)
    (houter : ∀ j, c.lvl0 ≤ j → j ≤ (canonicalSchedule h).depth → ∀ zLv : Data r,
      OuterLoopInv c frontier h3 tmp x j zLv →
      ∃ μLv : PMF (Data r),
        ExecCodeDist c.w outerBody zLv μLv
          ((cLvl * (subtreeCount (canonicalSchedule h) c.lvl0 j *
            subtreeNodeCost (canonicalSchedule h) j) : ℕ) : ℝ≥0∞) ∧
        μLv.map (fun y => c.seeds y.mem) =
          subtreeRowStepLaw (canonicalSchedule h) (canonicalSchedule_concentrationReady h)
            c.S c.lvl0 c.u₀ j (c.seeds zLv.mem) ∧
        ∀ y ∈ μLv.support, OuterLoopInv c frontier h3 tmp x (j + 1) y) :
    let P := canonicalSchedule h
    ∃ μ : PMF (Data r),
      ExecCodeDist c.w
        (topSubtreeLoopCode (tmp ⟨0, by omega⟩) rDepth (tmp ⟨1, by omega⟩)
          rLvl0 (tmp ⟨2, by omega⟩) outerBody)
        x μ
        (((cLvl + 7) * ∑ j ∈ Finset.Icc c.lvl0 P.depth,
          subtreeCount P c.lvl0 j * subtreeNodeCost P j : ℕ) : ℝ≥0∞) ∧
      (∀ g : P.SeedAssignment,
        (μ.map fun y => c.seeds y.mem) g =
          subtreeSeedDensity P (canonicalSchedule_concentrationReady h)
            c.S c.lvl0 c.u₀ (c.seeds x.mem) g) ∧
      ∀ y ∈ μ.support, SampleSubtreeSeedsPost c frontier tmp x y := by
  intro P
  have hO0 := outerTop_init_inv c hU hlvl0_d h3 htmp htf hx_b hclmul himg₀ fun k =>
    ⟨(htup₀ k).f0_eq, (htup₀ k).f1_eq, (htup₀ k).f2_eq, (htup₀ k).f3_eq.trans (congrArg Fin.val
      (SeedAssignment.mem_activeAt_iff.mp
        (himg₀.le (Finset.mem_image_of_mem c.origKey (Finset.mem_univ k)))).2), (htup₀ k).tags_eq⟩
  have hfit1 : Fits c.w 1 := lt_of_eq_of_lt hO0.r_one.symm (hO0.bounded.1 (tmp ⟨0, by omega⟩))
  have hfitd1 : Fits c.w (P.depth + 1) :=
    lt_of_eq_of_lt hO0.r_depth1.symm (hO0.bounded.1 (tmp ⟨1, by omega⟩))
  let x₁ := x.set (tmp ⟨0, by omega⟩) 1
  let x₂ := x₁.set (tmp ⟨1, by omega⟩) (P.depth + 1)
  have hev2 : (Op.bin .add (tmp ⟨1, by omega⟩) rDepth (tmp ⟨0, by omega⟩)).eval c.w x₁ =
      some x₂ := by
    rw [Op.eval_bin]
    update_simp [hd_ne0]
    rw [hx_depth]
    exact Data.put_of_fits hfitd1
  have hev3 : (Op.copy (B := .standard) (tmp ⟨2, by omega⟩) rLvl0).eval c.w x₂ =
      some (x₂.set (tmp ⟨2, by omega⟩) c.lvl0) := congrArg (fun v => some (x₂.set _ v))
    (by update_simp [hl_ne0, hl_ne1] using hx_lvl0)
  let term (j : ℕ) : ℕ := subtreeCount P c.lvl0 j * subtreeNodeCost P j
  have hadd := Nat.add_sub_of_le (Nat.le_succ_of_le hlvl0_d)
  obtain ⟨μ, hexL, hlawL, hsupL⟩ := execCodeDist_loop_for_law
    (cond := .lt (tmp ⟨2, by omega⟩) (tmp ⟨1, by omega⟩)) (body := outerBody)
    (I := fun j z => c.lvl0 ≤ j ∧ OuterLoopInv c frontier h3 tmp x j z)
    (obs := fun z => c.seeds z.mem) (T_step := fun j => ((cLvl * term j : ℕ) : ℝ≥0∞))
    (stepLaw := subtreeRowStepLaw P (canonicalSchedule_concentrationReady h) c.S c.lvl0 c.u₀)
    (n := P.depth + 1) (fun j hj z ⟨h0j, hI⟩ =>
      let ⟨μLv, he, hl, hs⟩ := houter j h0j (Nat.le_of_lt_succ hj) z hI
      ⟨Cond.holds_lt.mpr (lt_of_eq_of_lt hI.r_j (hj.trans_eq hI.r_depth1.symm)),
        μLv, he, hl, fun y hy => ⟨Nat.le_succ_of_le h0j, hs y hy⟩⟩)
    (fun z ⟨_, hI⟩ hc => Nat.lt_irrefl _
      (lt_of_eq_of_lt hI.r_j.symm ((Cond.holds_lt.mp hc).trans_eq hI.r_depth1)))
    (P.depth + 1 - c.lvl0) c.lvl0 hadd _ ⟨le_rfl, hO0⟩
  have hexTop := (ExecCodeDist.op (o := .const (tmp ⟨0, by omega⟩) 1) (Data.put_of_fits hfit1))
    |>.seq_pure ((ExecCodeDist.op hev2).seq_pure ((ExecCodeDist.op hev3).seq_pure hexL))
  refine ⟨μ, hexTop.mono ?_, fun g => (congrFun (congrArg DFunLike.coe hlawL) g).trans
      ((foldStepPMF_subtreeRowStepLaw_eq _ c.S c.u₀ (c.seeds x.mem) _ hadd.le g).trans
        (by rw [hadd, subtreeSeedDensity])), fun y hy => ?_⟩
  · have htpos (j : ℕ) (hj : j ≤ P.depth) : 1 ≤ term j :=
      Nat.mul_pos (Nat.two_pow_pos _) ((P.nFloor_pos j hj).trans (nFloor_le_subtreeNodeCost P j))
    have hsum : ∑ t ∈ Finset.range (P.depth + 1 - c.lvl0), (cLvl * term (c.lvl0 + t) + 2) ≤
        (cLvl + 2) * ∑ j ∈ Finset.Icc c.lvl0 P.depth, term j := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
      exact Finset.sum_le_sum fun t ht => by
        nlinarith only [htpos (c.lvl0 + t) (Nat.le_of_lt_succ
          ((Nat.add_lt_add_left (Finset.mem_range.mp ht) c.lvl0).trans_eq hadd))]
    have hS1 : 1 ≤ ∑ j ∈ Finset.Icc c.lvl0 P.depth, term j := (htpos c.lvl0 hlvl0_d).trans
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, hlvl0_d⟩))
    exact_mod_cast (show 1 + (1 + (1 + (2 + ∑ t ∈ Finset.range (P.depth + 1 - c.lvl0),
        (cLvl * term (c.lvl0 + t) + 2)))) ≤
        (cLvl + 7) * ∑ j ∈ Finset.Icc c.lvl0 P.depth, term j by nlinarith only [hsum, hS1])
  · obtain ⟨σ, hbuf⟩ := (hsupL y hy).2.buf
    have hyI := (hsupL y hy).2
    rw [dite_eq_right (Nat.not_succ_le_self _)] at hbuf
    exact ⟨hyI.bounded, hyI.frontier_eq, hyI.regs_eq, hyI.clmul,
      levelDescTableRep_of_subtreeBitFrame h hU hdesc hyI.bit_frame, hyI.mem_frame, hyI.bit_frame,
      fun j hj v hnot => hyI.seed_off j hj v fun ⟨_, hs⟩ => hnot hs,
      fun j hj v hs => hyI.seed_good j hj (Nat.lt_succ_of_le hj) v hs,
      ⟨σ, fun _ _ hle => hbuf.1 _ _ hle, hbuf.2⟩⟩

end

/-- Existence of a parameter-free, width-free (`¬ReadsWidth`) `Code .standard` emitter for
top-down subtree seed sampling across non-root levels `c.lvl0 .. P.depth`
(`1 ≤ c.lvl0 ≤ P.depth`) using external radix-sort scratch bases `rsBases`, realizing the exact
joint density `subtreeSeedDensity` and per-outcome `SampleSubtreeSeedsPost` in expected time at
most `cTot * ∑ j ∈ Finset.Icc c.lvl0 P.depth, subtreeCount P c.lvl0 j * subtreeNodeCost P j`. -/
theorem exists_sampleSubtreeSeeds_code :
    ∃ nTmp cTot : ℕ,
      ∃ emit : ∀ {r : ℕ}, Fin r → (Fin (WordEncoding.width SubtreeSampleInput) → Fin r) →
          (Fin nTmp → Fin r) → Code .standard r,
        ∀ {r : ℕ} (frontier : Fin r)
          (src : Fin (WordEncoding.width SubtreeSampleInput) → Fin r)
          (tmp : Fin nTmp → Fin r),
          LoopRegLayout frontier src tmp →
          ¬ (emit frontier src tmp).ReadsWidth ∧
          ∀ {U V n R p_min q_min p_max q_max : ℕ}
            {h : ValidRegime U V n R p_min q_min p_max q_max}
            (c : SubtreeLoopCtx h) (rsBases : RadixScratchBases) (x : Data r),
            SampleSubtreeSeedsPre c rsBases frontier src x →
            let P := canonicalSchedule h
            ∃ μ : PMF (Data r),
              ExecCodeDist c.w (emit frontier src tmp) x μ
                ((cTot * ∑ j ∈ Finset.Icc c.lvl0 P.depth,
                  subtreeCount P c.lvl0 j * subtreeNodeCost P j : ℕ) : ℝ≥0∞) ∧
              (∀ g : P.SeedAssignment,
                (μ.map fun y => c.seeds y.mem) g =
                  subtreeSeedDensity P (canonicalSchedule_concentrationReady h)
                    c.S c.lvl0 c.u₀ (c.seeds x.mem) g) ∧
              ∀ y ∈ μ.support, SampleSubtreeSeedsPost c frontier tmp x y := by
  obtain ⟨nSp, cSp, eSp, hSp⟩ := realizes_readSubtreeLevelSpan.mapSimulates .exactStandard
  obtain ⟨nChk, cChk, eChk, hChk⟩ := realizes_checkItemNodeEq
  obtain ⟨nPi, cPi, ePI, hPI⟩ := realizes_prepNodeSeedInner.mapSimulates .exactStandard
  obtain ⟨nPl, cPl, ePL, hPL⟩ := realizes_prepNodeSeedLeaf.mapSimulates .exactStandard
  obtain ⟨nNs, cNs, eNS, hNS⟩ := canonical_sampleNodeSeed_step
  obtain ⟨nPr, cPr, ePR, hPR⟩ := realizes_prepRouteNodeSlice.mapSimulates .exactStandard
  obtain ⟨nRt, cRt, eRt, hRt⟩ := realizes_routeNodeSliceGen.mapSimulates .exactStandard
  obtain ⟨nPc, cPc, ePC, hPC⟩ := realizes_prepCompressLeaf.mapSimulates .exactStandard
  obtain ⟨nCl, cCl, eCL, hCL⟩ := realizes_compressLeafLoop.mapSimulates .exactStandard
  let nSub := nSp + nChk + nPi + nPl + nNs + nPr + nRt + nPc + nCl + 2
  let cNode := 9 * cChk + 145 * cPi + 97 * cPl + 744 * cNs +
    193 * cPr + 379 * cRt + 145 * cPc + 29 * cCl + 23
  refine ⟨12 + 62 + nSub, cNode + 97 * cSp + 7 + 7, fun frontier src tmp =>
    topSubtreeLoopCode (tmp ⟨0, by omega⟩) (src 11) (tmp ⟨1, by omega⟩) (src 0) (tmp ⟨2, by omega⟩)
      (outerLevelStepCode (tmp ⟨0, by omega⟩) (tmp ⟨2, by omega⟩) (tmp ⟨4, by omega⟩)
        (tmp ⟨6, by omega⟩) (tmp ⟨8, by omega⟩) (emitSpanCode eSp (by omega) frontier src tmp)
        (innerNodeStepCode (tmp ⟨0, by omega⟩) (tmp ⟨5, by omega⟩) (tmp ⟨3, by omega⟩)
          (tmp ⟨6, by omega⟩) (tmp ⟨7, by omega⟩) (emitScanCode eChk (by omega) frontier src tmp)
          (emitInnerBranchPosCode ePI eNS ePR eRt le_rfl
            (by omega) (by omega) (by omega) (by omega) frontier src tmp)
          (emitInnerBranchNegCode ePL eNS ePC eCL le_rfl
            (by omega) (by omega) (by omega) (by omega) frontier src tmp))), ?_⟩
  intro r frontier src tmp hreg
  refine ⟨?_, fun {U V n R p_min q_min p_max q_max h} c rsBases x hpre => ?_⟩
  · simp only [topSubtreeLoopCode, outerLevelStepCode, innerNodeStepCode, Code.ReadsWidth, not_or]
    exact ⟨False.elim, Op.readsWidth_bin _ _ _ _, False.elim,
      emitSpanCode_not_readsWidth hSp (by omega) hreg, False.elim, False.elim,
      ⟨⟨Op.readsWidth_bin _ _ _ _, emitScanCode_not_readsWidth hChk (by omega) hreg⟩,
        emitInnerBranchPosCode_not_readsWidth hPI hNS hPR hRt le_rfl
          (by omega) (by omega) (by omega) (by omega) hreg,
        emitInnerBranchNegCode_not_readsWidth hPL hNS hPC hCL le_rfl
          (by omega) (by omega) (by omega) (by omega) hreg⟩,
      Op.readsWidth_bin _ _ _ _⟩
  · obtain ⟨-, ⟨-, hhi0⟩, -⟩ := (c.seeds x.mem).ancestorsGood_invariants
      hpre.root_bounds c.lvl0 hpre.lvl0_le c.u₀ hpre.anc_good
    have hlen_max : c.len ≤ workMaxSubtreeItems (canonicalSchedule h) :=
      ((Finset.card_fin c.len).symm.trans ((Finset.card_image_of_injective _ hpre.origKey_inj).symm
        |>.trans (congrArg Finset.card hpre.img_eq))).le.trans
        (hhi0.trans (nHigh_le_workMax _ hpre.lvl0_pos hpre.lvl0_le))
    refine canonical_topSubtreeLoop_step c (by omega) hreg.tmp_inj hreg.tmp_ne_fr
      (hreg.src_ne_tmp 11 _) (hreg.src_ne_tmp 0 _) (hreg.src_ne_tmp 0 _)
      hpre.u_le hpre.lvl0_le hpre.bounded
      ((congrFun hpre.input_eq 11).trans (encSubtreeSampleInput_coord_11 _))
      ((congrFun hpre.input_eq 0).trans (encSubtreeSampleInput_coord_0 _))
      hpre.clmul hpre.desc hpre.img_eq hpre.tup_eq fun j h0j hjd zLv hOuter =>
      canonical_outerLevel_step c hpre.toSubtreeBranchPre hpre.desc hreg h0j hjd hSp (by omega)
        hpre.img_eq hOuter fun σ₀ hmono htup rIdx hr z hInv => ?_
    have h1j : 1 ≤ j := hpre.lvl0_pos.trans h0j
    have hslice := sliceItems_canonical_props c hpre.u_le h0j h1j hjd hr hpre.root_bounds
      hpre.origKey_inj hpre.img_eq hpre.anc_good
      (fun i hi v => hOuter.seed_off i (hi.le.trans (h0j.trans hjd)) v
        fun ⟨_, hle, _⟩ => Nat.not_lt_of_ge hle hi)
      hOuter.seed_good hmono htup hInv.rem_tup
    obtain ⟨hwk, hrs_j⟩ := hpre.scratch.mono
      (lenR := c.levelCut zLv.mem σ₀ hjd (rIdx + 1) - c.levelCut zLv.mem σ₀ hjd rIdx)
      hpre.lvl0_pos h0j hjd ((Nat.sub_le _ _).trans (sliceCut_le_len _ _))
    exact canonical_innerNode_step c hpre.toSubtreeBranchPre hlen_max hpre.desc hreg
      h0j h1j hjd hr le_rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hChk hPI hPL hNS hPR hRt hPC hCL hmono htup hInv hslice hrs_j
      ((Set.union_subset_union_right _ hwk).trans hpre.mod_sub)

/-! ## Section 5: Non-Vacuity Witness

Instantiates `exists_sampleSubtreeSeeds_code` on a concrete register bank `Fin (25 + nTmp)` and a
concrete `ValidRegime` at `w = 2 * thresholdLogN 1 1 + 3`. Unconditionally proves width-freedom
(`¬ReadsWidth`), the root-load bounds for `S₀ = P.paddedDom P.initPaddedDict`, the full-subtree
`foldStepPMF_subtreeRowStepLaw_eq` identity against `subtreeSeedDensity`, and `w`-bit fits of every
word in `encSubtreeLoopCfg (toSubtreeLoopCfg (canonicalTreeLayout h w 0))`. Conditionally on
`SampleSubtreeSeedsPre` (whose `RadixScratchValid` placement is witnessed unconditionally in
`SubtreeSample.ExecBranch`, while `ClmulTabRep`, `LevelDescTableRep`, good ancestor seeds, and a
staged `EntryTupInv` are not populated here), invokes the emitted code to obtain `ExecCodeDist`,
exact `subtreeSeedDensity`, and `SampleSubtreeSeedsPost`. -/

private example :
    let L := thresholdLogN 1 1
    let w := 2 * L + 3
    ∃ (nTmp cTot : ℕ) (code : Code .standard (25 + nTmp))
      (h : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1),
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      let S₀ := P.paddedDom P.initPaddedDict
      let u₀ : Fin (P.numNodes 1) := ⟨0, P.numNodes_pos 1⟩
      ¬ code.ReadsWidth ∧
      (P.nLow 0 ≤ S₀.card ∧ S₀.card ≤ P.nHigh 0) ∧
      (∀ s₀ g, foldStepPMF (subtreeRowStepLaw P (canonicalSchedule_concentrationReady h) S₀ 1 u₀)
        1 P.depth s₀ g =
        subtreeSeedDensity P (canonicalSchedule_concentrationReady h) S₀ 1 u₀ s₀ g) ∧
      (∀ i, Fits w (encSubtreeLoopCfg (toSubtreeLoopCfg tl) i)) ∧
      ∀ (c : SubtreeLoopCtx h) (rb : RadixScratchBases) (x : Data (25 + nTmp)),
        SampleSubtreeSeedsPre c rb 0 (fun i : Fin 24 => ⟨1 + i.val, by omega⟩) x →
        ∃ μ : PMF (Data (25 + nTmp)),
          ExecCodeDist c.w code x μ
            ((cTot * ∑ j ∈ Finset.Icc c.lvl0 P.depth,
              subtreeCount P c.lvl0 j * subtreeNodeCost P j : ℕ) : ℝ≥0∞) ∧
          (∀ g, (μ.map fun y => c.seeds y.mem) g =
            subtreeSeedDensity P (canonicalSchedule_concentrationReady h)
              c.S c.lvl0 c.u₀ (c.seeds x.mem) g) ∧
          ∀ y ∈ μ.support,
            SampleSubtreeSeedsPost c 0 (fun j : Fin nTmp => ⟨25 + j.val, by omega⟩) x y := by
  intro L w
  obtain ⟨nTmp, cTot, emit, hEmit⟩ := exists_sampleSubtreeSeeds_code
  obtain ⟨hnw, hrun⟩ := hEmit (r := 25 + nTmp) 0 (fun i : Fin 24 => ⟨1 + i.val, by omega⟩)
    (fun j => ⟨25 + j.val, by omega⟩)
    ⟨fun _ _ he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val he)),
      fun (i : Fin 24) j he => absurd (congrArg Fin.val he) (show 1 + i.val ≠ 25 + j.val by omega),
      fun j he => absurd (congrArg Fin.val he) (show 25 + j.val ≠ 0 by omega),
      fun i he => absurd (congrArg Fin.val he) (show 1 + i.val ≠ 0 by omega)⟩
  have hL4 : 4 ≤ L := ValidRegime.four_le_thresholdLogN 1 1
  have hpow : (2 ^ L) ^ (1 + 1) = (2 ^ (2 * L)) ^ 1 := by rw [pow_one, ← Nat.pow_mul, mul_comm L 2]
  have h : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1 :=
    ⟨le_rfl, le_rfl, le_rfl, by decide, le_rfl, hpow.le, hpow.ge, Nat.two_pow_pos L, le_rfl, by
      rw [Nat.log_pow Nat.one_lt_two L]
      exact Nat.le_mul_of_pos_right _ (by omega)⟩
  let P := canonicalSchedule h
  have hU : 2 ^ (2 * L) ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos (Nat.le_add_right _ _)
  have h50 : 50 < 2 ^ w :=
    lt_of_lt_of_le (by decide : 50 < 2 ^ 6) (Nat.pow_le_pow_right Nat.two_pos (by omega))
  obtain ⟨-, hfit_tb, hsp_8⟩ := fits_layoutTotalBits_and_space h hU (by omega : 2 ≤ 2 ^ w)
  have hfit_sp : Fits w (totalSpaceWords h w) :=
    hsp_8.trans (validRegime_eight_mul_n_mul_w_lt_two_pow h hU)
  have hfit_w : Fits w w := Nat.lt_two_pow_self
  obtain ⟨hds, hsa, haw, hwa⟩ := seedRegion_le_waitRegion P
  obtain ⟨hat, htc, hpf⟩ := workRadixArr_le_forest P
  have htb := lt_of_le_of_lt hpf (forestBitOff_lt_layoutTotalBits h)
  have hci : workRadixCntOffOf P ≤ workSubtreeItemsOffOf P := Nat.le_add_right _ _
  have hib : workSubtreeItemsOffOf P ≤ workBucketCntOffOf P := Nat.le_add_right _ _
  have hbp : workBucketCntOffOf P ≤ workRootPrefOffOf P := Nat.le_add_right _ _
  have hftb (v : ℕ) (hv : v ≤ layoutTotalBits h) : Fits w v := Fits.of_le hfit_tb hv
  have hcl : clmulChunkBits P.cap ≤ w := by
    refine (clmulChunkBits_le P.cap).trans ?_
    rw [canonicalSchedule_cap h, max_eq_left (show 2 ≤ 2 ^ L from
      Nat.pow_le_pow_right Nat.two_pos (by omega : 1 ≤ L)), Nat.log_pow Nat.one_lt_two L]
    omega
  have hd_le : P.depth ≤ w := ((canonicalSchedule_depth h).le.trans (h.treeDepth_le_redundancyRatio
    |>.trans h.redundancyRatio_le_log)).trans ((Nat.log_pow Nat.one_lt_two L).le.trans (by omega))
  have hst : (canonicalTreeLayout h w 0).mm.streamBase ≤ totalSpaceWords h w :=
    (Nat.le_add_right _ _).trans_eq ((canonical_streamBase_add_eq h).trans (Nat.zero_add _))
  have hdt : Fits w (toSubtreeLoopCfg (canonicalTreeLayout h w 0)).sc.dtChars ∧
      Fits w (toSubtreeLoopCfg (canonicalTreeLayout h w 0)).sc.dtRep := by
    dsimp only [toSubtreeLoopCfg, canonicalTreeLayout, DfsProbe.mkCanonicalDfsEnv,
      mkCanonicalScalars]
    rw [FeistelPerm.childRouterRep_eq, FeistelPerm.childRouterChars_eq,
      canonicalSchedule_epsInv h, canonicalSchedule_alphaInv h, routerEpsInv_eq, routerAlphaInv_eq]
    split_ifs <;> exact ⟨lt_of_le_of_lt (by decide) h50, lt_of_le_of_lt (by decide) h50⟩
  refine ⟨nTmp, cTot, emit 0 _ _, h, hnw,
    ⟨P.matchesExternal_initPaddedDict.card_lo, P.matchesExternal_initPaddedDict.card_hi⟩,
    fun s₀ g => (foldStepPMF_subtreeRowStepLaw_eq _ _ _ s₀ P.depth (Nat.add_comm 1 P.depth).le
      g).trans (by rw [Nat.add_comm 1 P.depth, subtreeSeedDensity]),
    encSubtreeLoopCfg_fits (encSharedEvalScalars_fits hfit_w (Fits.of_le hfit_sp hst)
      (Fits.of_le hfit_sp ((Nat.le_add_right (0 + scratchWords P w) (clmulWords P w)).trans hst))
      (Nat.two_pow_pos w) (Fits.of_le hfit_w hcl) hdt.1 hdt.2)
      (Fits.of_le hfit_w hd_le) (hftb (descBaseOffOf P) (by omega))
      (Fits.of_le hfit_w (canonical_descFieldBits_bounds h hU).2)
      (hftb (altSeedRegionOffOf P) (by omega)) (Fits.of_le hfit_w (canonical_ptrBits_bounds h hU).2)
      (hftb (workRadixArrOffOf P) (by omega)) (hftb (workRadixTmpOffOf P) (by omega))
      (hftb (workRadixCntOffOf P) (by omega)) (hftb (workSubtreeItemsOffOf P) (by omega))
      (hftb (workBucketCntOffOf P) (by omega)), hrun⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

end
