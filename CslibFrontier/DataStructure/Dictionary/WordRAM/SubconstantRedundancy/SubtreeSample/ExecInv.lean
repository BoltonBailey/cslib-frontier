/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.ExecSteps
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.LoopDensity
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UpdateSimp

/-!
# Loop Invariants and Transitions for Subtree Seed Sampling (`SubtreeSample.ExecInv`)

Original formalization infrastructure toward `#5349` (Algorithm 4 in [LiLiangYuZhou2024],
[arXiv:2310.20536v1, Section 5.5](https://arxiv.org/html/2310.20536v1#S5)). Defines the
Word-RAM loop invariants and state-transition theorems connecting `SubtreeSample.ExecSteps`
(`SampleNodeSeedPost`, `RouteNodeSlicePost`, `CompressLeafPost`) and `SubtreeSample.LoopDensity`
(`sliceCut`, `spliceSlicePerm`) for the compiled top-down subtree seed-sampling loop over
`Code .standard`:

1. **Bitstream frame and descriptor preservation (`§1`)**: `SubtreeBitFrame` (single-bit
   preservation outside `[workRadixArrOffOf, workRootPrefOffOf)` and the active-region seed
   slices of subtree nodes) and `levelDescTableRep_of_subtreeBitFrame` under `U ≤ 2 ^ w` alone.
2. **Tuple predicates, loop context, and invariants (`§2`)**: `PrimTupAt`, `LeafTupAt`,
   `SubtreeLoopCtx` (with `seeds` and `levelCut`), `EntryTupInv`, `OuterLoopInv`,
   `InnerLoopRegs`, and `InnerLoopInv`. Word-level framing is parameterized by an arbitrary
   allocated footprint `modSet : Set ℕ` (`∀ a < frontier, a ∉ modSet → mem a = mem₀ a`), matching
   `SampleNodeSeedPost.mem_frame` and `Memory.Modifies` (instantiated downstream with
   `subtreeStepModSet` union the external radix-sort scratch region). Scalar scratch slots in
   `tmp` follow the layout `0 = 1`, `1 = depth + 1`, `2 = j`, `3 = baseJ`, `4 = subCnt`,
   `5 = isInner`, `6 = rIdx`, `8 = lo`, `9 = hi` (leaving slots `7`, `10`, `11` free for
   intra-step `curNode`, `lenR`, and `flag`).
3. **Initialization and slice scanning (`§3`)**: `checkItemNodeEq_val_eq_lt_hi`,
   `outerTop_init_inv` (deriving `Fits w (depth + 1)` from `U ≤ 2 ^ w`), and `outerSpan_init_inv`.
4. **Pre- and post-sampling slice properties (`§4`)**: `SliceItemsProps`,
   `sliceItems_canonical_props` (combining `sliceCut` membership,
   `TreeSchedule.SeedAssignment.ancestorsGood_of_subtree_and_base`, `ancestorsGood_invariants`,
   and `testBit_readBitSlice` low-bit truncation), `PostSampleProps`, and
   `postSample_canonical_props`.
5. **Inner and outer loop transitions (`§5`)**: `InnerStepPost`, `finishInnerStep_pos` (inner-level
   routing with `RouteNodeSlicePost`), `finishInnerStep_neg` (leaf-level compression with
   `CompressLeafPost`), and `finishOuterStep_inv` (advancing `j` to `j + 1` using
   `InnerLoopInv.seed_j_off` directly, without a `PMF` support premise).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.SubtreeBitFrame`:
  single-bit preservation predicate outside the subtree-sampling workspace and subtree seed slices.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.PrimTupAt`,
  `LeafTupAt`: per-slot `ItemTuple` representation predicates for level-`j` primitive coordinates
  and compressed leaf coordinates at `depth`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.SubtreeLoopCtx`,
  `SubtreeLoopCtx.seeds`, `SubtreeLoopCtx.levelCut`: static parameter bundle, extracted seed
  assignment abbreviation, and entry-level `sliceCut` boundary abbreviation.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.EntryTupInv`:
  whole-buffer `PrimTupAt` invariant at level entry under permutation `σ₀`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.OuterLoopInv`,
  `InnerLoopRegs`, `InnerLoopInv`: outer-loop invariant, shared inner-loop register bundle
  (slots `0..6`), and inner-loop invariant (adding slot `8`, seed-row tracking, and buffer state).
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.SliceItemsProps`,
  `PostSampleProps`, `InnerStepPost`: pre-sampling slice-readiness, post-sampling preservation, and
  inner-step transition postcondition bundles.

## Main results

* `levelDescTableRep_of_subtreeBitFrame`: preserves canonical `LevelDescTableRep` across
  `SubtreeBitFrame` under `U ≤ 2 ^ w`.
* `checkItemNodeEq_val_eq_lt_hi`: equates the `checkItemNodeEqProg` indicator bit on a monotone `f`
  at `hiCur ≥ sliceCut f curNode` (when the in-bounds `f3` field matches `f`) with
  `if hiCur < sliceCut f (curNode + 1) then 1 else 0`.
* `outerTop_init_inv`: establishes `OuterLoopInv` at `j = c.lvl0` after setting slots `0, 1, 2`.
* `outerSpan_init_inv`: initializes `InnerLoopInv` at `rIdx = 0` and proves the closing cutoff
  `c.levelCut zLv.mem σ₀ hjd (subtreeCount P c.lvl0 j) = c.len`.
* `sliceItems_canonical_props`: derives `SliceItemsProps` for node `baseJ + rIdx` under
  `U ≤ 2 ^ c.w` and root-load bounds `P.nLow 0 ≤ c.S.card ∧ c.S.card ≤ P.nHigh 0`.
* `postSample_canonical_props`: derives `PostSampleProps` from a single-bit node-seed/bucket
  frame (implied by `SampleNodeSeedPost.bit_frame`) under `U ≤ 2 ^ c.w`.
* `finishInnerStep_pos`, `finishInnerStep_neg`: establish `InnerStepPost` (the two-instruction
  `Code .standard` tail `copy rLo rHi`, `add rR rR r1`, the `Function.update` seed-row step, and
  `InnerLoopInv` at `rIdx + 1`) after `RouteNodeSlicePost` or `CompressLeafPost`.
* `finishOuterStep_inv`: advances `OuterLoopInv` from `j` to `j + 1` from a completed
  `InnerLoopInv` at `rIdx = subtreeCount P c.lvl0 j`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase
open TreeSchedule (SeedAssignment)

section

variable {U V n R p_min q_min p_max q_max : ℕ}

/-! ## Section 1: Bitstream Frame and Shared Layout Helpers -/

/-- Single-bit preservation on `canonicalTreeLayout h w base` for every `pos < layoutTotalBits h`
outside `[workRadixArrOffOf, workRootPrefOffOf)` and outside the active-region (`useAlt`) seed
slice of every node `v` at level `j ≤ depth` lying in the subtree of `(lvl0, u₀)`. -/
@[expose] def SubtreeBitFrame (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base lvl0 : ℕ) (u₀ : Fin ((canonicalSchedule h).numNodes lvl0))
    (useAlt : ℕ) (mem₀ mem : ℕ → ℕ) : Prop :=
  let P := canonicalSchedule h
  ∀ pos < layoutTotalBits h,
    (pos < workRadixArrOffOf P ∨ workRootPrefOffOf P ≤ pos) →
    (∀ (j : ℕ), j ≤ P.depth → ∀ (v : Fin (P.numNodes j)),
      P.InSubtree lvl0 u₀ j v →
      pos < seedNodeBitOff P useAlt j v.val ∨
        seedNodeBitOff P useAlt j v.val + P.nodeHashSeedBits j ≤ pos) →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase pos 1 w mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase pos 1 w mem₀

private theorem workspace_chain (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    descBaseOffOf P + (P.depth + 1) * (24 * descFieldBits P) ≤ seedRegionOffOf P ∧
    seedRegionOffOf P ≤ altSeedRegionOffOf P ∧
    altSeedRegionOffOf P ≤ waitRegionOffOf P ∧
    waitRegionOffOf P ≤ workRadixArrOffOf P ∧
    workRadixArrOffOf P ≤ workRadixTmpOffOf P ∧
    workRadixTmpOffOf P ≤ workSubtreeItemsOffOf P ∧
    workSubtreeItemsOffOf P ≤ workBucketCntOffOf P ∧
    workBucketCntOffOf P ≤ workRootPrefOffOf P ∧
    workRootPrefOffOf P < layoutTotalBits h := by
  obtain ⟨h1, h2, h3, h4⟩ := seedRegion_le_waitRegion (canonicalSchedule h)
  obtain ⟨h5, h6, h7⟩ := workRadixArr_le_forest (canonicalSchedule h)
  exact ⟨h1, h2, h3, h4, h5, h6.trans (Nat.le_add_right _ _), Nat.le_add_right _ _,
    Nat.le_add_right _ _, h7.trans_lt (forestBitOff_lt_layoutTotalBits h)⟩

private theorem primCoordAt_eq_of_lt {P : TreeSchedule} {s₁ s₂ : P.SeedAssignment} {j : ℕ}
    (hj : j ≤ P.depth)
    (heq : ∀ (i : ℕ) (hi : i < j) (v : Fin (P.numNodes i)),
      s₁.seed i (hi.le.trans hj) v = s₂.seed i (hi.le.trans hj) v)
    (x : Fin P.paddedUniv) : s₁.primCoordAt j hj x = s₂.primCoordAt j hj x :=
  (SeedAssignment.primCoordAt_congr_ancestors hj (s₁.nodeAt j hj x)
    (fun i hi => heq i hi _) x).2 rfl

private theorem quotAt_eq_of_lt {P : TreeSchedule} {s₁ s₂ : P.SeedAssignment} {j : ℕ}
    (h1 : 1 ≤ j) (hj : j ≤ P.depth)
    (heq : ∀ (i : ℕ) (hi : i < j) (v : Fin (P.numNodes i)),
      s₁.seed i (hi.le.trans hj) v = s₂.seed i (hi.le.trans hj) v)
    (x : Fin P.paddedUniv) : s₁.quotAt j h1 hj x = s₂.quotAt j h1 hj x :=
  SeedAssignment.quotAt_congr_ancestors h1 hj (s₁.nodeAt j hj x) (fun i hi => heq i hi _) x rfl

private theorem tmp_ne {r nTmp : ℕ} {tmp : Fin nTmp → Fin r} (htmp : Function.Injective tmp)
    (a b : ℕ) {ha : a < nTmp} {hb : b < nTmp} (hne : a ≠ b) : tmp ⟨a, ha⟩ ≠ tmp ⟨b, hb⟩ :=
  fun he => hne (congrArg Fin.val (htmp he))

private theorem set_two_regs_ne {r : ℕ} (z : Data r) {a b i : Fin r} {va vb : ℕ}
    (ha : i ≠ a) (hb : i ≠ b) : ((z.set a va).set b vb).regs i = z.regs i := by
  update_simp

/-- The canonical `LevelDescTableRep` lies strictly before both seed regions and the workspace, so
any `SubtreeBitFrame` preserves it under `U ≤ 2 ^ w`. -/
theorem levelDescTableRep_of_subtreeBitFrame {w base lvl0 useAlt : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    {u₀ : Fin ((canonicalSchedule h).numNodes lvl0)} {mem₀ mem : ℕ → ℕ}
    (hdesc : LevelDescTableRep (canonicalSchedule h)
      (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase
      (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w
      (canonicalSchedule h).cap mem₀)
    (hbf : SubtreeBitFrame h w base lvl0 u₀ useAlt mem₀ mem) :
    LevelDescTableRep (canonicalSchedule h)
      (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase
      (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w
      (canonicalSchedule h).cap mem := by
  obtain ⟨-, hfbw⟩ := canonical_descFieldBits_bounds h hU
  obtain ⟨hds, hsa, haw, hwa, hat, hti, hic, hcp, hpt⟩ := workspace_chain h
  refine hdesc.congr fun off _ hoff => readBitsAt_congr_single_bits hfbw fun b hb => ?_
  dsimp only [canonicalTreeLayout, DfsProbe.mkCanonicalDfsEnv] at hoff hb
  refine hbf (off + b) (by omega) (Or.inl (by omega)) fun j hjd v _ => Or.inl ?_
  have hsb := (seedNodeBitOff_bounds (canonicalSchedule h) useAlt hjd v.val v.isLt).1
  split_ifs at hsb <;> omega

/-! ## Section 2: Tuple Predicates, Loop Context, and Invariants -/

/-- Per-slot `ItemTuple` encoding of key `xk`'s level-`j` primitive coordinates, prior quotient
(when `1 < j`), level-`j` node index, and preserved `(f4, f5)` tag pair under `g`. -/
structure PrimTupAt {P : TreeSchedule} (g : P.SeedAssignment) {j : ℕ} (hjd : j ≤ P.depth)
    (t : ItemTuple) (xk : Fin P.paddedUniv) (tag : ℕ × ℕ) : Prop where
  /-- Field `f0` holds the left primitive coordinate `primXL`. -/
  f0_eq : t.f0 = primXL (g.primCoordAt j hjd xk).2
  /-- Field `f1` holds the right primitive coordinate `primXR`. -/
  f1_eq : t.f1 = primXR (g.primCoordAt j hjd xk).2
  /-- When `1 < j`, field `f2` holds the level-`(j - 1)` quotient `quotAt (j - 1)`. -/
  f2_eq : ∀ h1lt : 1 < j,
    t.f2 = (g.quotAt (j - 1) (Nat.le_sub_one_of_lt h1lt) ((Nat.sub_le j 1).trans hjd) xk).val
  /-- Field `f3` holds the level-`j` node index `nodeAt j`. -/
  f3_eq : t.f3 = (g.nodeAt j hjd xk).val
  /-- Fields `(f4, f5)` equal the preserved payload tag pair `tag`. -/
  tags_eq : (t.f4, t.f5) = tag

/-- Per-slot `ItemTuple` encoding of key `xk`'s compressed leaf coordinates (`idAt`, `quotAt`,
`nodeAt` at `P.depth`) and preserved `(f4, f5)` tag pair under `g` (`f1` is unconstrained). -/
structure LeafTupAt {P : TreeSchedule} (g : P.SeedAssignment)
    (t : ItemTuple) (xk : Fin P.paddedUniv) (tag : ℕ × ℕ) : Prop where
  /-- Field `f0` holds the compressed leaf ID `idAt P.depth`. -/
  f0_eq : t.f0 = (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl xk).val
  /-- Field `f2` holds the leaf quotient `quotAt P.depth`. -/
  f2_eq : t.f2 = (g.quotAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl xk).val
  /-- Field `f3` holds the leaf node index `nodeAt P.depth`. -/
  f3_eq : t.f3 = (g.nodeAt P.depth le_rfl xk).val
  /-- Fields `(f4, f5)` equal the preserved payload tag pair `tag`. -/
  tags_eq : (t.f4, t.f5) = tag

private theorem primTupAt_congr {P : TreeSchedule} {g₁ g₂ : P.SeedAssignment} {j : ℕ}
    {hjd : j ≤ P.depth} {t₁ t₂ : ItemTuple} {xk : Fin P.paddedUniv} {tag : ℕ × ℕ}
    (ht : t₂ = t₁) (hp : g₂.primCoordAt j hjd xk = g₁.primCoordAt j hjd xk)
    (hq : ∀ h1lt : 1 < j,
      g₂.quotAt (j - 1) (Nat.le_sub_one_of_lt h1lt) ((Nat.sub_le j 1).trans hjd) xk =
        g₁.quotAt (j - 1) (Nat.le_sub_one_of_lt h1lt) ((Nat.sub_le j 1).trans hjd) xk)
    (h : PrimTupAt g₁ hjd t₁ xk tag) : PrimTupAt g₂ hjd t₂ xk tag := by
  subst ht
  exact ⟨h.f0_eq.trans (congrArg (fun p => primXL p.2) hp.symm),
    h.f1_eq.trans (congrArg (fun p => primXR p.2) hp.symm),
    fun h1lt => (h.f2_eq h1lt).trans (congrArg Fin.val (hq h1lt).symm),
    h.f3_eq.trans (congrArg (fun p => p.1.val) hp.symm), h.tags_eq⟩

/-- Static parameters shared across the outer and inner invariants of a top-down subtree
seed-sampling run under regime `h`. -/
structure SubtreeLoopCtx (h : ValidRegime U V n R p_min q_min p_max q_max) where
  /-- Machine word width. -/
  w : ℕ
  /-- Base word address of the canonical dictionary block. -/
  base : ℕ
  /-- Subtree root level. -/
  lvl0 : ℕ
  /-- Number of active items stored in the subtree buffer. -/
  len : ℕ
  /-- Seed-region selector (`0` for primary seeds, nonzero for alternate seeds). -/
  useAlt : ℕ
  /-- Subtree root node at level `lvl0`. -/
  u₀ : Fin ((canonicalSchedule h).numNodes lvl0)
  /-- Global active padded key set. -/
  S : Finset (Fin (canonicalSchedule h).paddedUniv)
  /-- Initial key associated with each subtree-buffer index. -/
  origKey : Fin len → Fin (canonicalSchedule h).paddedUniv
  /-- Initial `(f4, f5)` payload-tag pair associated with each subtree-buffer index. -/
  origTags : Fin len → ℕ × ℕ
  /-- Allowed word-level modification set below the initial frontier (e.g.,
  `subtreeStepModSet h w base` union the external radix-sort scratch region). -/
  modSet : Set ℕ

variable {h : ValidRegime U V n R p_min q_min p_max q_max}

/-- Seed assignment extracted from `mem` in `c`'s active seed region on
`canonicalTreeLayout h c.w c.base`. -/
noncomputable abbrev SubtreeLoopCtx.seeds (c : SubtreeLoopCtx h) (mem : ℕ → ℕ) :
    (canonicalSchedule h).SeedAssignment :=
  extractAllSeeds (canonicalSchedule h) c.useAlt
    (canonicalTreeLayout h c.w c.base).mm.streamBase (canonicalSchedule h).cap c.w mem

/-- Entry-level `sliceCut` boundary for the `rIdx`-th node `subtreeBase P c.lvl0 c.u₀.val j + rIdx`
of the subtree at level `j`, ordered by `c.seeds memLv` and permutation `σ₀`. -/
noncomputable abbrev SubtreeLoopCtx.levelCut (c : SubtreeLoopCtx h) (memLv : ℕ → ℕ)
    (σ₀ : Equiv.Perm (Fin c.len)) {j : ℕ} (hjd : j ≤ (canonicalSchedule h).depth) (rIdx : ℕ) : ℕ :=
  sliceCut (fun k => ((c.seeds memLv).nodeAt j hjd (c.origKey (σ₀ k))).val)
    (subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j + rIdx)

/-- Whole-buffer `PrimTupAt` invariant at level `j` under permutation `σ₀` and memory `mem`. -/
@[expose] def EntryTupInv (c : SubtreeLoopCtx h) {j : ℕ} (hjd : j ≤ (canonicalSchedule h).depth)
    (σ₀ : Equiv.Perm (Fin c.len)) (mem : ℕ → ℕ) : Prop :=
  ∀ k : Fin c.len,
    PrimTupAt (c.seeds mem) hjd (readItemTuple (canonicalItemBuf h c.w c.base) mem k.val)
      (c.origKey (σ₀ k)) (c.origTags (σ₀ k))

/-- Outer-loop invariant before processing level `j` (and at loop exit `j = depth + 1`), tracking
scalar slots `0..2`, memory/bitstream framing from `x`, seed preservation and goodness strictly
below `j`, and the sorted subtree item buffer. -/
structure OuterLoopInv {r nTmp : ℕ} (c : SubtreeLoopCtx h) (frontier : Fin r) (h3 : 3 ≤ nTmp)
    (tmp : Fin nTmp → Fin r) (x : Data r) (j : ℕ) (z : Data r) : Prop where
  /-- All registers and memory cells of `z` are `c.w`-bit bounded. -/
  bounded : z.Bounded c.w
  /-- The frontier register is unchanged from `x`. -/
  frontier_eq : z.regs frontier = x.regs frontier
  /-- Every register outside `frontier` and `Set.range tmp` is unchanged from `x`. -/
  regs_eq : ∀ i, i ≠ frontier → (∀ j', tmp j' ≠ i) → z.regs i = x.regs i
  /-- Slot `0` holds the constant `1`. -/
  r_one : z.regs (tmp ⟨0, by omega⟩) = 1
  /-- Slot `1` holds `depth + 1`. -/
  r_depth1 : z.regs (tmp ⟨1, by omega⟩) = (canonicalSchedule h).depth + 1
  /-- Slot `2` holds the current outer-loop level `j`. -/
  r_j : z.regs (tmp ⟨2, by omega⟩) = j
  /-- The shared Four-Russians `clmul` lookup table is preserved. -/
  clmul : ClmulTabRep (canonicalTreeLayout h c.w c.base).dfs.sc.clmulBase
    (clmulChunkBits (canonicalSchedule h).cap) c.w z.mem
  /-- Every allocated word below `x.regs frontier` outside `c.modSet` is unchanged from `x`. -/
  mem_frame : ∀ a < x.regs frontier, a ∉ c.modSet → z.mem a = x.mem a
  /-- Every bitstream bit outside the workspace and subtree seed slices matches `x.mem`. -/
  bit_frame : SubtreeBitFrame h c.w c.base c.lvl0 c.u₀ c.useAlt x.mem z.mem
  /-- Every seed outside subtree nodes at levels strictly below `j` matches `c.seeds x.mem`. -/
  seed_off : ∀ (i : ℕ) (hi : i ≤ (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes i)),
    ¬ (i < j ∧ (canonicalSchedule h).InSubtree c.lvl0 c.u₀ i v) →
    (c.seeds z.mem).seed i hi v = (c.seeds x.mem).seed i hi v
  /-- Every subtree node at a level strictly below `j` holds a good seed for its `primSetAt`. -/
  seed_good : ∀ (i : ℕ) (hi : i ≤ (canonicalSchedule h).depth), i < j →
    ∀ (v : Fin ((canonicalSchedule h).numNodes i)),
      (canonicalSchedule h).InSubtree c.lvl0 c.u₀ i v →
      (canonicalSchedule h).IsGoodNodeSeed i ((c.seeds z.mem).seed i hi v)
        ((c.seeds z.mem).primSetAt c.S i hi v)
  /-- Sorted item-buffer state: level-`j` `EntryTupInv` when `j ≤ depth`, or compressed
  `LeafTupAt` at `depth` when `depth < j`. -/
  buf :
    let P := canonicalSchedule h
    let g := c.seeds z.mem
    ∃ σ : Equiv.Perm (Fin c.len),
      if hjd : j ≤ P.depth then
        (∀ k₁ k₂ : Fin c.len, k₁.val ≤ k₂.val →
          (g.nodeAt j hjd (c.origKey (σ k₁))).val ≤ (g.nodeAt j hjd (c.origKey (σ k₂))).val) ∧
        EntryTupInv c hjd σ z.mem
      else
        (∀ k₁ k₂ : Fin c.len, k₁.val ≤ k₂.val →
          (g.nodeAt P.depth le_rfl (c.origKey (σ k₁))).val ≤
            (g.nodeAt P.depth le_rfl (c.origKey (σ k₂))).val) ∧
        ∀ k : Fin c.len,
          LeafTupAt g (readItemTuple (canonicalItemBuf h c.w c.base) z.mem k.val)
            (c.origKey (σ k)) (c.origTags (σ k))

/-- Shared inner-loop register and boundedness bundle covering `frontier`, non-`tmp` registers, and
scalar slots `0..6` (`1`, `depth + 1`, `j`, `baseJ`, `subCnt`, `isInner`, `rIdx`). -/
structure InnerLoopRegs {r nTmp : ℕ} (c : SubtreeLoopCtx h) (frontier : Fin r) (h7 : 7 ≤ nTmp)
    (tmp : Fin nTmp → Fin r) (x : Data r) (j rIdx : ℕ) (z : Data r) : Prop where
  /-- All registers and memory cells of `z` are `c.w`-bit bounded. -/
  bounded : z.Bounded c.w
  /-- The frontier register is unchanged from `x`. -/
  frontier_eq : z.regs frontier = x.regs frontier
  /-- Every register outside `frontier` and `Set.range tmp` is unchanged from `x`. -/
  regs_eq : ∀ i, i ≠ frontier → (∀ j', tmp j' ≠ i) → z.regs i = x.regs i
  /-- Slot `0` holds the constant `1`. -/
  r_one : z.regs (tmp ⟨0, by omega⟩) = 1
  /-- Slot `1` holds `depth + 1`. -/
  r_depth1 : z.regs (tmp ⟨1, by omega⟩) = (canonicalSchedule h).depth + 1
  /-- Slot `2` holds the current level `j`. -/
  r_j : z.regs (tmp ⟨2, by omega⟩) = j
  /-- Slot `3` holds `subtreeBase P c.lvl0 c.u₀.val j`. -/
  r_baseJ : z.regs (tmp ⟨3, by omega⟩) = subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j
  /-- Slot `4` holds `subtreeCount P c.lvl0 j`. -/
  r_subCnt : z.regs (tmp ⟨4, by omega⟩) = subtreeCount (canonicalSchedule h) c.lvl0 j
  /-- Slot `5` holds `1` if `j < depth`, else `0`. -/
  r_isInner : z.regs (tmp ⟨5, by omega⟩) = if j < (canonicalSchedule h).depth then 1 else 0
  /-- Slot `6` holds the inner-loop node offset `rIdx`. -/
  r_idx : z.regs (tmp ⟨6, by omega⟩) = rIdx

/-- Inner-loop invariant at level `j ≤ depth` after processing the first `rIdx` subtree nodes
`[baseJ, baseJ + rIdx)` starting from level-entry state `zLv` and permutation `σ₀`. -/
structure InnerLoopInv {r nTmp : ℕ} (c : SubtreeLoopCtx h) (frontier : Fin r) (h9 : 9 ≤ nTmp)
    (tmp : Fin nTmp → Fin r) (x zLv : Data r) (σ₀ : Equiv.Perm (Fin c.len))
    {j : ℕ} (hjd : j ≤ (canonicalSchedule h).depth) (rIdx : ℕ) (z : Data r) : Prop where
  /-- Boundedness, frontier/non-`tmp` preservation, and scalar slots `0..6`. -/
  regs : InnerLoopRegs c frontier (by omega) tmp x j rIdx z
  /-- Slot `8` holds the current slice start `c.levelCut zLv.mem σ₀ hjd rIdx`. -/
  r_lo : z.regs (tmp ⟨8, h9⟩) = c.levelCut zLv.mem σ₀ hjd rIdx
  /-- The shared Four-Russians `clmul` lookup table is preserved. -/
  clmul : ClmulTabRep (canonicalTreeLayout h c.w c.base).dfs.sc.clmulBase
    (clmulChunkBits (canonicalSchedule h).cap) c.w z.mem
  /-- Every allocated word below `x.regs frontier` outside `c.modSet` is unchanged from `x`. -/
  mem_frame : ∀ a < x.regs frontier, a ∉ c.modSet → z.mem a = x.mem a
  /-- Every bitstream bit outside the workspace and subtree seed slices matches `x.mem`. -/
  bit_frame : SubtreeBitFrame h c.w c.base c.lvl0 c.u₀ c.useAlt x.mem z.mem
  /-- Every seed at a level `i ≠ j` matches the level-entry assignment `c.seeds zLv.mem`. -/
  seed_ne : ∀ (i : ℕ) (hi : i ≤ (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes i)),
    i ≠ j → (c.seeds z.mem).seed i hi v = (c.seeds zLv.mem).seed i hi v
  /-- Every level-`j` seed outside `[baseJ, baseJ + rIdx)` matches `c.seeds zLv.mem`. -/
  seed_j_off :
    let baseJ := subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j
    ∀ v : Fin ((canonicalSchedule h).numNodes j),
      (v.val < baseJ ∨ baseJ + rIdx ≤ v.val) →
      (c.seeds z.mem).seed j hjd v = (c.seeds zLv.mem).seed j hjd v
  /-- Every already-processed level-`j` node `baseJ + r'` (`r' < rIdx`) holds a good seed. -/
  good_lt :
    let P := canonicalSchedule h
    let baseJ := subtreeBase P c.lvl0 c.u₀.val j
    ∀ r' < rIdx, ∀ hr' : baseJ + r' < P.numNodes j,
      P.IsGoodNodeSeed j ((c.seeds z.mem).seed j hjd ⟨baseJ + r', hr'⟩)
        ((c.seeds z.mem).primSetAt c.S j hjd ⟨baseJ + r', hr'⟩)
  /-- Every unprocessed buffer slot `k ≥ cut rIdx` retains its level-entry `ItemTuple`. -/
  rem_tup : ∀ k : Fin c.len, c.levelCut zLv.mem σ₀ hjd rIdx ≤ k.val →
    readItemTuple (canonicalItemBuf h c.w c.base) z.mem k.val =
      readItemTuple (canonicalItemBuf h c.w c.base) zLv.mem k.val
  /-- Processed prefix `[0, cut rIdx)` and suffix-fixing permutation `σr`: routed and sorted by
  `nodeAt (j + 1)` below `(baseJ + rIdx) * 2 ^ branchBits j` when `j < depth`, or `σr = σ₀` with
  compressed `LeafTupAt` entries when `j = depth`. -/
  buf :
    let P := canonicalSchedule h
    let baseJ := subtreeBase P c.lvl0 c.u₀.val j
    let cut := c.levelCut zLv.mem σ₀ hjd rIdx
    let g := c.seeds z.mem
    let ib := canonicalItemBuf h c.w c.base
    ∃ σr : Equiv.Perm (Fin c.len),
      (∀ k : Fin c.len, cut ≤ k.val → σr k = σ₀ k) ∧
      if hlt : j < P.depth then
        (∀ k₁ k₂ : Fin c.len, k₁.val ≤ k₂.val → k₂.val < cut →
          (g.nodeAt (j + 1) hlt (c.origKey (σr k₁))).val ≤
            (g.nodeAt (j + 1) hlt (c.origKey (σr k₂))).val) ∧
        ∀ k : Fin c.len, k.val < cut →
          (g.nodeAt (j + 1) hlt (c.origKey (σr k))).val <
            (baseJ + rIdx) * 2 ^ P.branchBits j ∧
          PrimTupAt g hlt (readItemTuple ib z.mem k.val) (c.origKey (σr k)) (c.origTags (σr k))
      else
        σr = σ₀ ∧
        ∀ k : Fin c.len, k.val < cut →
          LeafTupAt g (readItemTuple ib z.mem k.val) (c.origKey (σ₀ k)) (c.origTags (σ₀ k))

/-! ## Section 3: Slice-Scan Indicator and Loop Initialization -/

/-- On a monotone key-node sequence `f`, for any cursor `hiCur ≥ sliceCut f curNode` whose in-bounds
`f3` field matches `f`, the `checkItemNodeEqProg` return indicator equals `1` when
`hiCur < sliceCut f (curNode + 1)` and `0` otherwise. -/
theorem checkItemNodeEq_val_eq_lt_hi {len curNode hiCur : ℕ} {buf : ItemBufEnv}
    {mem : ℕ → ℕ} {f : Fin len → ℕ}
    (hmono : ∀ k₁ k₂ : Fin len, k₁.val ≤ k₂.val → f k₁ ≤ f k₂)
    (hlo : sliceCut f curNode ≤ hiCur)
    (hf3 : ∀ hlt : hiCur < len, (readItemTuple buf mem hiCur).f3 = f ⟨hiCur, hlt⟩) :
    (if hiCur < len ∧
        readBitsAt buf.streamBase (buf.itemsBitOff + hiCur * buf.stride + 3 * buf.fieldBits)
          buf.fieldBits buf.w mem = curNode
     then 1 else 0) =
    (if hiCur < sliceCut f (curNode + 1) then 1 else 0) := by
  by_cases hlt_hi : hiCur < sliceCut f (curNode + 1)
  · have hlt_l : hiCur < len := hlt_hi.trans_le (sliceCut_le_len f (curNode + 1))
    have hfk := (sliceCut_le_and_lt_iff hmono ⟨hiCur, hlt_l⟩ curNode).mp ⟨hlo, hlt_hi⟩
    rw [ite_eq_left hlt_hi]
    exact ite_eq_left ⟨hlt_l, (hf3 hlt_l).trans hfk⟩
  · rw [ite_eq_right hlt_hi]
    exact ite_eq_right fun ⟨hlt_l, heq⟩ => hlt_hi
      ((sliceCut_le_and_lt_iff hmono ⟨hiCur, hlt_l⟩ curNode).mpr ((hf3 hlt_l).symm.trans heq)).2

/-- Establishes `OuterLoopInv` at `j = c.lvl0` after loading `1`, `depth + 1`, and `c.lvl0` into
slots `0`, `1`, and `2` of `x`, deriving `Fits c.w (depth + 1)` from `U ≤ 2 ^ c.w`. -/
theorem outerTop_init_inv {r nTmp : ℕ} (c : SubtreeLoopCtx h) (hU : U ≤ 2 ^ c.w)
    (hlvl0_d : c.lvl0 ≤ (canonicalSchedule h).depth)
    {frontier : Fin r} (h3 : 3 ≤ nTmp) {tmp : Fin nTmp → Fin r}
    (htmp : Function.Injective tmp) (htf : ∀ j', tmp j' ≠ frontier)
    {x : Data r} (hx_b : x.Bounded c.w)
    (hclmul : ClmulTabRep (canonicalTreeLayout h c.w c.base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) c.w x.mem)
    (himg₀ : Finset.univ.image c.origKey =
      (c.seeds x.mem).activeAt c.S c.lvl0 hlvl0_d c.u₀)
    (htup₀ : ∀ k : Fin c.len,
      let t := readItemTuple (canonicalItemBuf h c.w c.base) x.mem k.val
      let g₀ := c.seeds x.mem
      t.f0 = primXL (g₀.primCoordAt c.lvl0 hlvl0_d (c.origKey k)).2 ∧
      t.f1 = primXR (g₀.primCoordAt c.lvl0 hlvl0_d (c.origKey k)).2 ∧
      (∀ h1lt : 1 < c.lvl0,
        t.f2 = (g₀.quotAt (c.lvl0 - 1) (Nat.le_sub_one_of_lt h1lt)
          ((Nat.sub_le c.lvl0 1).trans hlvl0_d) (c.origKey k)).val) ∧
      t.f3 = c.u₀.val ∧
      (t.f4, t.f5) = c.origTags k) :
    OuterLoopInv c frontier h3 tmp x c.lvl0
      (((x.set (tmp ⟨0, by omega⟩) 1).set (tmp ⟨1, by omega⟩)
        ((canonicalSchedule h).depth + 1)).set (tmp ⟨2, by omega⟩) c.lvl0) := by
  have hn2 := h.two_le_n
  have h2nU := h.two_mul_n_le_univ
  have hL_lt : Nat.log 2 n < c.w :=
    (Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega)).mpr (by omega)
  have hd_le : (canonicalSchedule h).depth ≤ Nat.log 2 n :=
    (canonicalSchedule_depth h).le.trans
      (h.treeDepth_le_redundancyRatio.trans h.redundancyRatio_le_log)
  have hfit_d1 : Fits c.w ((canonicalSchedule h).depth + 1) :=
    lt_of_le_of_lt (show (canonicalSchedule h).depth + 1 ≤ c.w by omega) Nat.lt_two_pow_self
  have hfit_1 : Fits c.w 1 := lt_of_le_of_lt (Nat.le_add_left 1 _) hfit_d1
  have hfit_l0 : Fits c.w c.lvl0 := lt_of_le_of_lt (hlvl0_d.trans (Nat.le_succ _)) hfit_d1
  have h01 : tmp ⟨0, by omega⟩ ≠ tmp ⟨1, by omega⟩ := tmp_ne htmp 0 1 (by decide)
  have h02 : tmp ⟨0, by omega⟩ ≠ tmp ⟨2, by omega⟩ := tmp_ne htmp 0 2 (by decide)
  have h12 : tmp ⟨1, by omega⟩ ≠ tmp ⟨2, by omega⟩ := tmp_ne htmp 1 2 (by decide)
  have hn_root (k : Fin c.len) :
      ((c.seeds x.mem).nodeAt c.lvl0 hlvl0_d (c.origKey k)).val = c.u₀.val :=
    congrArg Fin.val (SeedAssignment.mem_activeAt_iff.mp
      (Eq.mp (congrArg (c.origKey k ∈ ·) himg₀)
        (Finset.mem_image_of_mem c.origKey (Finset.mem_univ k)))).2
  refine ⟨((hx_b.set hfit_1).set hfit_d1).set hfit_l0,
    by update_simp [htf], fun i _ hnt => by update_simp [hnt],
    by update_simp [h01, h02], by update_simp [h12], by update_simp,
    hclmul, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ hlt _ ⟨hle, _⟩ => (Nat.not_lt_of_ge hle hlt).elim, Equiv.refl _, ?_⟩
  rw [dite_eq_left hlvl0_d]
  refine ⟨fun k₁ k₂ _ => le_of_eq ((hn_root k₁).trans (hn_root k₂).symm), fun k => ?_⟩
  obtain ⟨hf0, hf1, hf2, hf3, htags⟩ := htup₀ k
  exact ⟨hf0, hf1, hf2, hf3.trans (hn_root k).symm, htags⟩

/-- Initializes `InnerLoopInv` at `rIdx = 0` after `readSubtreeLevelSpanProg` populates slots `3..5`
and slots `6, 8` are zeroed, and proves the closing cutoff at `subtreeCount` equals `c.len`. -/
theorem outerSpan_init_inv {r nTmp j : ℕ} (c : SubtreeLoopCtx h)
    (h0j : c.lvl0 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    {frontier : Fin r} (h9 : 9 ≤ nTmp) {tmp : Fin nTmp → Fin r}
    (htmp : Function.Injective tmp) (htf : ∀ j', tmp j' ≠ frontier)
    {x zLv zSp : Data r} (σ₀ : Equiv.Perm (Fin c.len))
    (himg₀ : Finset.univ.image c.origKey =
      (c.seeds x.mem).activeAt c.S c.lvl0 (h0j.trans hjd) c.u₀)
    (hOuter : OuterLoopInv c frontier (by omega) tmp x j zLv)
    (hz_b : zSp.Bounded c.w) (hz_mem : zSp.mem = zLv.mem)
    (hz_fr : zSp.regs frontier = x.regs frontier)
    (hz_reg : ∀ i, i ≠ frontier → (∀ j', tmp j' ≠ i) → zSp.regs i = zLv.regs i)
    (hz_lt3 : ∀ (k : ℕ) (hk : k < 3),
      zSp.regs (tmp ⟨k, by omega⟩) = zLv.regs (tmp ⟨k, by omega⟩))
    (hz_3 : zSp.regs (tmp ⟨3, by omega⟩) = subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j)
    (hz_4 : zSp.regs (tmp ⟨4, by omega⟩) = subtreeCount (canonicalSchedule h) c.lvl0 j)
    (hz_5 : zSp.regs (tmp ⟨5, by omega⟩) = if j < (canonicalSchedule h).depth then 1 else 0) :
    let subCnt := subtreeCount (canonicalSchedule h) c.lvl0 j
    c.levelCut zLv.mem σ₀ hjd subCnt = c.len ∧
    InnerLoopInv c frontier h9 tmp x zLv σ₀ hjd 0
      ((zSp.set (tmp ⟨6, by omega⟩) 0).set (tmp ⟨8, h9⟩) 0) := by
  intro subCnt
  have hanc (i : ℕ) (hi : i < c.lvl0) (v : Fin ((canonicalSchedule h).numNodes i)) :
      (c.seeds zLv.mem).seed i (hi.le.trans (h0j.trans hjd)) v =
        (c.seeds x.mem).seed i (hi.le.trans (h0j.trans hjd)) v :=
    hOuter.seed_off i (hi.le.trans (h0j.trans hjd)) v fun ⟨_, hle, _⟩ => Nat.not_lt_of_ge hle hi
  have hrng (k : Fin c.len) :
      subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j ≤
        ((c.seeds zLv.mem).nodeAt j hjd (c.origKey (σ₀ k))).val ∧
      ((c.seeds zLv.mem).nodeAt j hjd (c.origKey (σ₀ k))).val <
        subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j + subCnt := by
    have hn0 : (c.seeds x.mem).nodeAt c.lvl0 (h0j.trans hjd) (c.origKey (σ₀ k)) = c.u₀ :=
      (SeedAssignment.mem_activeAt_iff.mp (Eq.mp (congrArg (c.origKey (σ₀ k) ∈ ·) himg₀)
        (Finset.mem_image_of_mem c.origKey (Finset.mem_univ (σ₀ k))))).2
    have hgn0 := (congrArg Prod.fst (primCoordAt_eq_of_lt (h0j.trans hjd) hanc
      (c.origKey (σ₀ k)))).trans hn0
    exact ((inSubtree_iff_range (canonicalSchedule h) c.u₀ _).mp
      ⟨h0j, ((c.seeds zLv.mem).ancestorAt_nodeAt h0j hjd _).trans hgn0⟩).2
  have hcut0 : c.levelCut zLv.mem σ₀ hjd 0 = 0 :=
    sliceCut_eq_zero_of_all_ge fun k => (hrng k).1
  have hcut_end : c.levelCut zLv.mem σ₀ hjd subCnt = c.len :=
    sliceCut_eq_len_of_all_lt fun k => (hrng k).2
  have hfit0 : Fits c.w 0 := Nat.two_pow_pos c.w
  have hslot (a : ℕ) (ha : a < 6) :
      ((zSp.set (tmp ⟨6, by omega⟩) 0).set (tmp ⟨8, h9⟩) 0).regs (tmp ⟨a, by omega⟩) =
        zSp.regs (tmp ⟨a, by omega⟩) :=
    set_two_regs_ne zSp (tmp_ne htmp a 6 (by omega)) (tmp_ne htmp a 8 (by omega))
  have h68 : tmp ⟨6, by omega⟩ ≠ tmp ⟨8, h9⟩ := tmp_ne htmp 6 8 (by decide)
  have hmem : ((zSp.set (tmp ⟨6, by omega⟩) 0).set (tmp ⟨8, h9⟩) 0).mem = zLv.mem := hz_mem
  refine ⟨hcut_end,
    ⟨⟨(hz_b.set hfit0).set hfit0,
      by update_simp [htf] using hz_fr,
      fun i hif hnt => by
        update_simp [hnt] using (hz_reg i hif hnt).trans (hOuter.regs_eq i hif hnt),
      (hslot 0 (by decide)).trans ((hz_lt3 0 (by decide)).trans hOuter.r_one),
      (hslot 1 (by decide)).trans ((hz_lt3 1 (by decide)).trans hOuter.r_depth1),
      (hslot 2 (by decide)).trans ((hz_lt3 2 (by decide)).trans hOuter.r_j),
      (hslot 3 (by decide)).trans hz_3, (hslot 4 (by decide)).trans hz_4,
      (hslot 5 (by decide)).trans hz_5,
      by update_simp [h68]⟩,
    by update_simp using hcut0.symm,
    by
      rw [hmem]
      exact hOuter.clmul,
    fun a ha hna => (congrFun hmem a).trans (hOuter.mem_frame a ha hna),
    by
      rw [hmem]
      exact hOuter.bit_frame,
    fun i hi v _ => by rw [hmem],
    fun v _ => by rw [hmem],
    fun _ hr' => (Nat.not_lt_zero _ hr').elim,
    fun k _ => by rw [hmem],
    σ₀, fun _ _ => rfl, ?_⟩⟩
  rw [hcut0]
  split_ifs
  · exact ⟨fun _ _ _ hk => (Nat.not_lt_zero _ hk).elim,
      fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
  · exact ⟨rfl, fun _ hk => (Nat.not_lt_zero _ hk).elim⟩

/-! ## Section 4: Pre- and Post-Sampling Slice Properties -/

private theorem readBitsAt_low_bits {streamBase off k m w : ℕ} {mem : ℕ → ℕ}
    (hw : 0 < w) (hkm : k ≤ m) (hmw : m ≤ w) :
    readBitsAt streamBase off k w mem = readBitsAt streamBase off m w mem % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.testBit_mod_two_pow]
  by_cases hr : r < k
  · rw [decide_eq_true hr, Bool.true_and, readBitsAt, readBitsAt,
      testBit_readBitSlice (Nat.mod_lt off hw) (hkm.trans hmw) mem hr,
      testBit_readBitSlice (Nat.mod_lt off hw) hmw mem (hr.trans_le hkm)]
  · rw [decide_eq_false hr, Bool.false_and]
    exact Nat.testBit_lt_two_pow ((readBitsAt_lt _ _ k _ _).trans_le
      (Nat.pow_le_pow_right Nat.two_pos (Nat.le_of_not_lt hr)))

private theorem activeAt_eq_slice {P : TreeSchedule} {S : Finset (Fin P.paddedUniv)}
    {lvl0 j len : ℕ} (h0j : lvl0 ≤ j) (hjd : j ≤ P.depth) (u₀ : Fin (P.numNodes lvl0))
    {g₀ g : P.SeedAssignment}
    (hanc : ∀ (i : ℕ) (hi : i < lvl0) (v : Fin (P.numNodes i)),
      g.seed i (hi.le.trans (h0j.trans hjd)) v = g₀.seed i (hi.le.trans (h0j.trans hjd)) v)
    {key : Fin len → Fin P.paddedUniv}
    (himg : Finset.univ.image key = g₀.activeAt S lvl0 (h0j.trans hjd) u₀)
    (hmono : ∀ k₁ k₂ : Fin len, k₁.val ≤ k₂.val →
      (g.nodeAt j hjd (key k₁)).val ≤ (g.nodeAt j hjd (key k₂)).val)
    (v : Fin (P.numNodes j)) (hsub : P.InSubtree lvl0 u₀ j v) :
    let f : Fin len → ℕ := fun k => (g.nodeAt j hjd (key k)).val
    let lo := sliceCut f v.val
    let hi := sliceCut f (v.val + 1)
    let keyAt : Fin (hi - lo) → Fin P.paddedUniv := fun i =>
      key ⟨lo + i.val, (Nat.add_lt_of_lt_sub' i.isLt).trans_le (sliceCut_le_len f _)⟩
    (∀ i : Fin (hi - lo), g.nodeAt j hjd (keyAt i) = v) ∧
    Finset.univ.image keyAt = g.activeAt S j hjd v := by
  intro f lo hi keyAt
  have hiff (k : Fin len) : (lo ≤ k.val ∧ k.val < hi) ↔ g.nodeAt j hjd (key k) = v :=
    (sliceCut_le_and_lt_iff hmono k v.val).trans ⟨Fin.ext, congrArg Fin.val⟩
  have hnk (i : Fin (hi - lo)) : g.nodeAt j hjd (keyAt i) = v :=
    (hiff _).mp ⟨Nat.le_add_right _ _, Nat.add_lt_of_lt_sub' i.isLt⟩
  refine ⟨hnk, Finset.ext fun x => ?_⟩
  simp only [Finset.mem_image, Finset.mem_univ, true_and, SeedAssignment.mem_activeAt_iff]
  constructor
  · rintro ⟨i, rfl⟩
    have hx := Eq.mp (congrArg (keyAt i ∈ ·) himg) (Finset.mem_image_of_mem key (Finset.mem_univ _))
    exact ⟨(SeedAssignment.mem_activeAt_iff.mp hx).1, hnk i⟩
  · rintro ⟨hxS, hnx⟩
    have hn0 : g₀.nodeAt lvl0 (h0j.trans hjd) x = u₀ :=
      (congrArg Prod.fst (primCoordAt_eq_of_lt (h0j.trans hjd) hanc x)).symm.trans
        ((g.ancestorAt_nodeAt h0j hjd x).symm.trans
          ((congrArg (P.ancestorAt h0j) hnx).trans hsub.2))
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Eq.mpr (congrArg (x ∈ ·) himg)
      (SeedAssignment.mem_activeAt_iff.mpr ⟨hxS, hn0⟩))
    obtain ⟨hge, hlt⟩ := (hiff k).mpr hnx
    exact ⟨⟨k.val - lo, Nat.sub_lt_sub_right hge hlt⟩,
      congrArg key (Fin.ext (Nat.add_sub_of_le hge))⟩

/-- Pre-sampling readiness bundle for the active slice `[lo, hi)` of subtree node
`⟨baseJ + rIdx, hcur⟩` at level `j`, supplying the slice-length, injectivity, `primSetAt` image,
and packed `readBitsAt` premises of `EmitNodeSeedSpec`. -/
structure SliceItemsProps (c : SubtreeLoopCtx h) {j : ℕ} (hjd : j ≤ (canonicalSchedule h).depth)
    (rIdx : ℕ) (hcur : subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j + rIdx <
      (canonicalSchedule h).numNodes j)
    (σ₀ : Equiv.Perm (Fin c.len)) (memLv memZ : ℕ → ℕ) : Prop where
  /-- Every key in `[lo, hi)` routes to `⟨baseJ + rIdx, hcur⟩` under `c.seeds memLv`. -/
  node_eq :
    let lo := c.levelCut memLv σ₀ hjd rIdx
    let hi := c.levelCut memLv σ₀ hjd (rIdx + 1)
    ∀ i : Fin (hi - lo),
      (c.seeds memLv).nodeAt j hjd
        (c.origKey (σ₀ ⟨lo + i.val,
          (Nat.add_lt_of_lt_sub' i.isLt).trans_le (sliceCut_le_len _ _)⟩)) =
        ⟨subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j + rIdx, hcur⟩
  /-- Slice length is at least `nLow j`. -/
  nLow_le : (canonicalSchedule h).nLow j ≤
    c.levelCut memLv σ₀ hjd (rIdx + 1) - c.levelCut memLv σ₀ hjd rIdx
  /-- Slice length is at most `nHigh j`. -/
  le_nHigh : c.levelCut memLv σ₀ hjd (rIdx + 1) - c.levelCut memLv σ₀ hjd rIdx ≤
    (canonicalSchedule h).nHigh j
  /-- Primitive IDs across the slice are pairwise distinct. -/
  items_inj :
    let lo := c.levelCut memLv σ₀ hjd rIdx
    let hi := c.levelCut memLv σ₀ hjd (rIdx + 1)
    Function.Injective fun i : Fin (hi - lo) =>
      ((c.seeds memLv).primCoordAt j hjd
        (c.origKey (σ₀ ⟨lo + i.val,
          (Nat.add_lt_of_lt_sub' i.isLt).trans_le (sliceCut_le_len _ _)⟩))).2
  /-- The slice's primitive-ID image equals `primSetAt` of `⟨baseJ + rIdx, hcur⟩` at entry. -/
  items_image :
    let lo := c.levelCut memLv σ₀ hjd rIdx
    let hi := c.levelCut memLv σ₀ hjd (rIdx + 1)
    Finset.univ.image (fun i : Fin (hi - lo) =>
      ((c.seeds memLv).primCoordAt j hjd
        (c.origKey (σ₀ ⟨lo + i.val,
          (Nat.add_lt_of_lt_sub' i.isLt).trans_le (sliceCut_le_len _ _)⟩))).2) =
      (c.seeds memLv).primSetAt c.S j hjd
        ⟨subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j + rIdx, hcur⟩
  /-- Reading `idBits j` bits at `f0` and `descFieldBits` bits at `f1` in `memZ` recovers
  `primXL` and `primXR` for every item in `[lo, hi)`. -/
  items_read :
    let P := canonicalSchedule h
    let sb := (canonicalTreeLayout h c.w c.base).mm.streamBase
    let stride := 6 * descFieldBits P + 1
    let lo := c.levelCut memLv σ₀ hjd rIdx
    let hi := c.levelCut memLv σ₀ hjd (rIdx + 1)
    ∀ i : Fin (hi - lo),
      let p := ((c.seeds memLv).primCoordAt j hjd
        (c.origKey (σ₀ ⟨lo + i.val,
          (Nat.add_lt_of_lt_sub' i.isLt).trans_le (sliceCut_le_len _ _)⟩))).2
      readBitsAt sb (workSubtreeItemsOffOf P + lo * stride + i.val * stride)
        (P.idBits j) c.w memZ = primXL p ∧
      readBitsAt sb (workSubtreeItemsOffOf P + lo * stride + i.val * stride + descFieldBits P)
        (descFieldBits P) c.w memZ = primXR p

/-- Derives `SliceItemsProps` for subtree node `baseJ + rIdx` (`1 ≤ j ≤ depth`,
`rIdx < subtreeCount`) from root-load bounds, ancestor goodness (with `hanc_eq` matching
`TreeSchedule.SeedAssignment.ancestorsGood_of_subtree_and_base`), monotone entry ordering,
`EntryTupInv`, and preservation of the unprocessed suffix in `memZ`. -/
theorem sliceItems_canonical_props {j rIdx : ℕ} (c : SubtreeLoopCtx h) (hU : U ≤ 2 ^ c.w)
    (h0j : c.lvl0 ≤ j) (h1j : 1 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    (hr_lt : rIdx < subtreeCount (canonicalSchedule h) c.lvl0 j)
    (hS : (canonicalSchedule h).nLow 0 ≤ c.S.card ∧ c.S.card ≤ (canonicalSchedule h).nHigh 0)
    (hinj_orig : Function.Injective c.origKey)
    {σ₀ : Equiv.Perm (Fin c.len)} {mem₀ memLv memZ : ℕ → ℕ}
    (himg₀ : Finset.univ.image c.origKey =
      (c.seeds mem₀).activeAt c.S c.lvl0 (h0j.trans hjd) c.u₀)
    (hanc₀ : ∀ (i : ℕ) (hi : i < c.lvl0),
      (canonicalSchedule h).IsGoodNodeSeed i
        ((c.seeds mem₀).seed i (hi.le.trans (h0j.trans hjd))
          ((canonicalSchedule h).ancestorAt hi.le c.u₀))
        ((c.seeds mem₀).primSetAt c.S i (hi.le.trans (h0j.trans hjd))
          ((canonicalSchedule h).ancestorAt hi.le c.u₀)))
    (hanc_eq : ∀ (i : ℕ) (hi : i < c.lvl0) (v : Fin ((canonicalSchedule h).numNodes i)),
      (c.seeds memLv).seed i (hi.le.trans (h0j.trans hjd)) v =
        (c.seeds mem₀).seed i (hi.le.trans (h0j.trans hjd)) v)
    (hgood : ∀ (i : ℕ) (hi : i ≤ (canonicalSchedule h).depth), i < j →
      ∀ (v : Fin ((canonicalSchedule h).numNodes i)),
        (canonicalSchedule h).InSubtree c.lvl0 c.u₀ i v →
        (canonicalSchedule h).IsGoodNodeSeed i ((c.seeds memLv).seed i hi v)
          ((c.seeds memLv).primSetAt c.S i hi v))
    (hmono : ∀ k₁ k₂ : Fin c.len, k₁.val ≤ k₂.val →
      ((c.seeds memLv).nodeAt j hjd (c.origKey (σ₀ k₁))).val ≤
        ((c.seeds memLv).nodeAt j hjd (c.origKey (σ₀ k₂))).val)
    (htup_lv : EntryTupInv c hjd σ₀ memLv)
    (hrem_tup : ∀ k : Fin c.len, c.levelCut memLv σ₀ hjd rIdx ≤ k.val →
      readItemTuple (canonicalItemBuf h c.w c.base) memZ k.val =
        readItemTuple (canonicalItemBuf h c.w c.base) memLv k.val) :
    SliceItemsProps c hjd rIdx
      ((Nat.add_lt_add_left hr_lt _).trans_le
        (subtreeBase_add_count_le (canonicalSchedule h) h0j c.u₀))
      σ₀ memLv memZ := by
  let P := canonicalSchedule h
  have hcur : subtreeBase P c.lvl0 c.u₀.val j + rIdx < P.numNodes j :=
    (Nat.add_lt_add_left hr_lt _).trans_le (subtreeBase_add_count_le P h0j c.u₀)
  let vCur : Fin (P.numNodes j) := ⟨subtreeBase P c.lvl0 c.u₀.val j + rIdx, hcur⟩
  have hv_sub : P.InSubtree c.lvl0 c.u₀ j vCur :=
    (inSubtree_iff_range P c.u₀ vCur).mpr ⟨h0j, Nat.le_add_right _ _, Nat.add_lt_add_left hr_lt _⟩
  have himg_k : Finset.univ.image (c.origKey ∘ σ₀) =
      (c.seeds mem₀).activeAt c.S c.lvl0 (h0j.trans hjd) c.u₀ := by
    rw [← Finset.image_image, Finset.image_univ_of_surjective σ₀.surjective, himg₀]
  obtain ⟨hnk, himg_sl⟩ := activeAt_eq_slice h0j hjd c.u₀ hanc_eq himg_k hmono vCur hv_sub
  have hanc_v := SeedAssignment.ancestorsGood_of_subtree_and_base hjd hv_sub hanc_eq
    (fun m hm v hs => hgood m (hm.le.trans hjd) hm v hs) hanc₀
  obtain ⟨hinj_p, ⟨hlo_act, hhi_act⟩, -⟩ :=
    (c.seeds memLv).ancestorsGood_invariants hS j hjd vCur hanc_v
  let lo := c.levelCut memLv σ₀ hjd rIdx
  let hi := c.levelCut memLv σ₀ hjd (rIdx + 1)
  let keyAt : Fin (hi - lo) → Fin P.paddedUniv := fun i =>
    c.origKey (σ₀ ⟨lo + i.val, (Nat.add_lt_of_lt_sub' i.isLt).trans_le (sliceCut_le_len _ _)⟩)
  have hinj_k : Function.Injective keyAt := fun i₁ i₂ he =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val (σ₀.injective (hinj_orig he))))
  have hcard : ((c.seeds memLv).activeAt c.S j hjd vCur).card = hi - lo :=
    (congrArg Finset.card himg_sl.symm).trans
      ((Finset.card_image_of_injective _ hinj_k).trans (Finset.card_fin _))
  have hmem_act (i : Fin (hi - lo)) : keyAt i ∈ (c.seeds memLv).activeAt c.S j hjd vCur :=
    Eq.mp (congrArg (keyAt i ∈ ·) himg_sl) (Finset.mem_image_of_mem keyAt (Finset.mem_univ i))
  obtain ⟨hfb1, hfbw⟩ := canonical_descFieldBits_bounds h hU
  have hid_fb := (canonical_idBits_le_descFieldBits h h1j hjd).2
  let proj := fun x => ((c.seeds memLv).primCoordAt j hjd x).2
  refine ⟨hnk, hlo_act.trans_eq hcard, hcard.symm.le.trans hhi_act,
    fun i₁ i₂ he => hinj_k (hinj_p (hmem_act i₁) (hmem_act i₂) he),
    Eq.trans (Finset.image_image (s := Finset.univ) (f := keyAt) (g := proj)).symm
      (congrArg (Finset.image proj) himg_sl), fun i => ?_⟩
  let ki : Fin c.len :=
    ⟨lo + i.val, (Nat.add_lt_of_lt_sub' i.isLt).trans_le (sliceCut_le_len _ _)⟩
  have ht_eq := hrem_tup ki (Nat.le_add_right _ _)
  let stride := 6 * descFieldBits P + 1
  have hoff : workSubtreeItemsOffOf P + lo * stride + i.val * stride =
      workSubtreeItemsOffOf P + (lo + i.val) * stride :=
    (Nat.add_assoc _ _ _).trans (congrArg (workSubtreeItemsOffOf P + ·)
      (Nat.add_mul lo i.val stride).symm)
  have hf0 : readBitsAt (canonicalTreeLayout h c.w c.base).mm.streamBase
      (workSubtreeItemsOffOf P + (lo + i.val) * stride) (descFieldBits P) c.w memZ =
      primXL (proj (c.origKey (σ₀ ki))) := (congrArg ItemTuple.f0 ht_eq).trans (htup_lv ki).f0_eq
  have hf1 : readBitsAt (canonicalTreeLayout h c.w c.base).mm.streamBase
      (workSubtreeItemsOffOf P + (lo + i.val) * stride + descFieldBits P)
      (descFieldBits P) c.w memZ = primXR (proj (c.origKey (σ₀ ki))) :=
    (congrArg ItemTuple.f1 ht_eq).trans (htup_lv ki).f1_eq
  rw [← hoff] at hf0 hf1
  exact ⟨(readBitsAt_low_bits (streamBase := (canonicalTreeLayout h c.w c.base).mm.streamBase)
      (off := workSubtreeItemsOffOf P + lo * stride + i.val * stride) (mem := memZ)
      (lt_of_lt_of_le Nat.one_pos (hfb1.trans hfbw)) hid_fb hfbw).trans
    ((congrArg (· % 2 ^ P.idBits j) hf0).trans
      (Nat.mod_eq_of_lt (primXL_lt h1j (proj (c.origKey (σ₀ ki)))))), hf1⟩

/-- Post-sampling preservation bundle after overwriting node `⟨baseJ + rIdx, hcur⟩`'s seed slice
(and, when `j < depth`, the bucket-count workspace) from `memZ` to `memY`. -/
structure PostSampleProps (c : SubtreeLoopCtx h) {j : ℕ} (hjd : j ≤ (canonicalSchedule h).depth)
    (rIdx : ℕ) (hcur : subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j + rIdx <
      (canonicalSchedule h).numNodes j)
    (σ₀ : Equiv.Perm (Fin c.len)) (mem₀ memLv memZ memY : ℕ → ℕ) : Prop where
  /-- The subtree bitstream frame from `mem₀` extends to `memY`. -/
  bit_frame : SubtreeBitFrame h c.w c.base c.lvl0 c.u₀ c.useAlt mem₀ memY
  /-- The level-`j` seed row updates strictly at `⟨baseJ + rIdx, hcur⟩`. -/
  seed_row :
    let P := canonicalSchedule h
    let cur := subtreeBase P c.lvl0 c.u₀.val j + rIdx
    (c.seeds memY).seed j hjd =
      Function.update ((c.seeds memZ).seed j hjd) ⟨cur, hcur⟩
        (extractNodeSeed P j (canonicalTreeLayout h c.w c.base).mm.streamBase
          (seedNodeBitOff P c.useAlt j cur) P.cap c.w memY)
  /-- All seed levels `i ≠ j` agree between `memY` and `memZ`. -/
  seed_ne : ∀ (i : ℕ) (hi : i ≤ (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes i)),
    i ≠ j → (c.seeds memY).seed i hi v = (c.seeds memZ).seed i hi v
  /-- Every packed item tuple in `[0, c.len)` is unchanged from `memZ` to `memY`. -/
  tup_eq : ∀ idx < c.len,
    readItemTuple (canonicalItemBuf h c.w c.base) memY idx =
      readItemTuple (canonicalItemBuf h c.w c.base) memZ idx
  /-- Every key in `[lo, hi)` still routes to `⟨baseJ + rIdx, hcur⟩` under `c.seeds memY`. -/
  slice_node :
    let lo := c.levelCut memLv σ₀ hjd rIdx
    let hi := c.levelCut memLv σ₀ hjd (rIdx + 1)
    ∀ i : Fin (hi - lo),
      (c.seeds memY).nodeAt j hjd
        (c.origKey (σ₀ ⟨lo + i.val,
          (Nat.add_lt_of_lt_sub' i.isLt).trans_le (sliceCut_le_len _ _)⟩)) =
        ⟨subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j + rIdx, hcur⟩
  /-- Every item in `[lo, hi)` satisfies `PrimTupAt` under `c.seeds memY`. -/
  slice_tup :
    let lo := c.levelCut memLv σ₀ hjd rIdx
    let hi := c.levelCut memLv σ₀ hjd (rIdx + 1)
    ∀ i : Fin (hi - lo),
      let k : Fin c.len :=
        ⟨lo + i.val, (Nat.add_lt_of_lt_sub' i.isLt).trans_le (sliceCut_le_len _ _)⟩
      PrimTupAt (c.seeds memY) hjd
        (readItemTuple (canonicalItemBuf h c.w c.base) memY (lo + i.val))
        (c.origKey (σ₀ k)) (c.origTags (σ₀ k))

/-- Derives `PostSampleProps` from a single-bit frame `hy_bits` preserving every bit outside node
`baseJ + rIdx`'s seed slice and (when `j < depth`) `[workBucketCntOffOf, workRootPrefOffOf)`
(directly discharged by `SampleNodeSeedPost.bit_frame` at `width = 1`). -/
theorem postSample_canonical_props {j rIdx : ℕ} (c : SubtreeLoopCtx h) (hU : U ≤ 2 ^ c.w)
    (h0j : c.lvl0 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    (hr_lt : rIdx < subtreeCount (canonicalSchedule h) c.lvl0 j)
    (hlen_max : c.len ≤ workMaxSubtreeItems (canonicalSchedule h))
    {σ₀ : Equiv.Perm (Fin c.len)} {mem₀ memLv memZ memY : ℕ → ℕ}
    (hbf : SubtreeBitFrame h c.w c.base c.lvl0 c.u₀ c.useAlt mem₀ memZ)
    (hseed_ne : ∀ (i : ℕ) (hi : i ≤ (canonicalSchedule h).depth)
      (v : Fin ((canonicalSchedule h).numNodes i)),
      i ≠ j → (c.seeds memZ).seed i hi v = (c.seeds memLv).seed i hi v)
    (hrem_tup : ∀ k : Fin c.len, c.levelCut memLv σ₀ hjd rIdx ≤ k.val →
      readItemTuple (canonicalItemBuf h c.w c.base) memZ k.val =
        readItemTuple (canonicalItemBuf h c.w c.base) memLv k.val)
    (htup_lv : EntryTupInv c hjd σ₀ memLv)
    (hnk :
      let lo := c.levelCut memLv σ₀ hjd rIdx
      let hi := c.levelCut memLv σ₀ hjd (rIdx + 1)
      ∀ i : Fin (hi - lo),
        (c.seeds memLv).nodeAt j hjd
          (c.origKey (σ₀ ⟨lo + i.val,
            (Nat.add_lt_of_lt_sub' i.isLt).trans_le (sliceCut_le_len _ _)⟩)) =
          ⟨subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j + rIdx,
            (Nat.add_lt_add_left hr_lt _).trans_le
              (subtreeBase_add_count_le (canonicalSchedule h) h0j c.u₀)⟩)
    (hy_bits :
      let P := canonicalSchedule h
      let nodeBitOff := seedNodeBitOff P c.useAlt j (subtreeBase P c.lvl0 c.u₀.val j + rIdx)
      ∀ pos < layoutTotalBits h,
        (pos < nodeBitOff ∨ nodeBitOff + P.nodeHashSeedBits j ≤ pos) →
        (j < P.depth → pos < workBucketCntOffOf P ∨ workRootPrefOffOf P ≤ pos) →
        readBitsAt (canonicalTreeLayout h c.w c.base).mm.streamBase pos 1 c.w memY =
          readBitsAt (canonicalTreeLayout h c.w c.base).mm.streamBase pos 1 c.w memZ) :
    PostSampleProps c hjd rIdx
      ((Nat.add_lt_add_left hr_lt _).trans_le
        (subtreeBase_add_count_le (canonicalSchedule h) h0j c.u₀))
      σ₀ mem₀ memLv memZ memY := by
  obtain ⟨-, hfbw⟩ := canonical_descFieldBits_bounds h hU
  obtain ⟨-, -, haw, hwa, hat, hti, hic, hcp, hpt⟩ := workspace_chain h
  let cur := subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j + rIdx
  have hcur : cur < (canonicalSchedule h).numNodes j :=
    (Nat.add_lt_add_left hr_lt _).trans_le
      (subtreeBase_add_count_le (canonicalSchedule h) h0j c.u₀)
  let vCur : Fin ((canonicalSchedule h).numNodes j) := ⟨cur, hcur⟩
  have hv_sub : (canonicalSchedule h).InSubtree c.lvl0 c.u₀ j vCur :=
    (inSubtree_iff_range (canonicalSchedule h) c.u₀ vCur).mpr
      ⟨h0j, Nat.le_add_right _ _, Nat.add_lt_add_left hr_lt _⟩
  have hsb_it : seedNodeBitOff (canonicalSchedule h) c.useAlt j
        (subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j + rIdx) +
      (canonicalSchedule h).nodeHashSeedBits j ≤ workSubtreeItemsOffOf (canonicalSchedule h) :=
    seedNodeBitOff_add_le_workSubtreeItemsOffOf (canonicalSchedule h) c.useAlt hjd hcur
  obtain ⟨hrow, hne⟩ := extractAllSeeds_step_node
    (streamBase := (canonicalTreeLayout h c.w c.base).mm.streamBase) (useAlt := c.useAlt)
    (mem := memZ) (mem' := memY) h hU hjd vCur fun pos _ hhi hsep => by
      have hp_w : pos < waitRegionOffOf (canonicalSchedule h) := by split_ifs at hhi <;> omega
      exact hy_bits pos (by omega) hsep (fun _ => Or.inl (by omega))
  have hne_lv (i : ℕ) (hi : i ≤ (canonicalSchedule h).depth)
      (v : Fin ((canonicalSchedule h).numNodes i)) (hij : i ≠ j) :=
    (hne i hi v hij).trans (hseed_ne i hi v hij)
  have htup (idx : ℕ) (hidx : idx < c.len) :
      readItemTuple (canonicalItemBuf h c.w c.base) memY idx =
        readItemTuple (canonicalItemBuf h c.w c.base) memZ idx := by
    have hslot := workSubtreeItemsOffOf_add_mul_le_workBucketCntOffOf (canonicalSchedule h)
      (Nat.succ_le_of_lt (hidx.trans_le hlen_max))
    rw [Nat.succ_mul] at hslot
    have hbit (pos : ℕ)
        (h1 : workSubtreeItemsOffOf (canonicalSchedule h) +
          idx * (6 * descFieldBits (canonicalSchedule h) + 1) ≤ pos)
        (h2 : pos < workSubtreeItemsOffOf (canonicalSchedule h) +
          idx * (6 * descFieldBits (canonicalSchedule h) + 1) +
          6 * descFieldBits (canonicalSchedule h)) :=
      hy_bits pos (by omega) (Or.inr (by omega)) (fun _ => Or.inl (by omega))
    dsimp only [readItemTuple, itemSlotBitOff, canonicalItemBuf]
    congr 1 <;> exact readBitsAt_congr_single_bits hfbw fun b hb =>
      hbit _ (by omega) (by omega)
  refine ⟨fun pos hp hw hs =>
      (hy_bits pos hp (hs j hjd vCur hv_sub)
        (fun _ => hw.imp_left fun ha => by omega)).trans (hbf pos hp hw hs),
    hrow, hne, htup,
    fun i => (congrArg Prod.fst (primCoordAt_eq_of_lt hjd
      (fun m hm v => hne_lv m (hm.le.trans hjd) v hm.ne) _)).trans (hnk i),
    fun i => ?_⟩
  let ki : Fin c.len := ⟨c.levelCut memLv σ₀ hjd rIdx + i.val,
    (Nat.add_lt_of_lt_sub' i.isLt).trans_le (sliceCut_le_len _ _)⟩
  exact primTupAt_congr ((htup ki.val ki.isLt).trans (hrem_tup ki (Nat.le_add_right _ _)))
    (primCoordAt_eq_of_lt hjd (fun m hm v => hne_lv m (hm.le.trans hjd) v hm.ne) _)
    (fun h1lt => quotAt_eq_of_lt (Nat.le_sub_one_of_lt h1lt) ((Nat.sub_le j 1).trans hjd)
      (fun m hm v => hne_lv m (hm.le.trans ((Nat.sub_le j 1).trans hjd)) v (by omega)) _)
    (htup_lv ki)

/-! ## Section 5: Inner and Outer Loop Transitions -/

/-- Postcondition of an inner-loop step advancing from `z'` to `yEnd`: the two-instruction
`Code .standard` tail (`copy rLo rHi`, `add rR rR r1`) executes within `2` steps, the level-`j`
seed row updates strictly at `⟨baseJ + rIdx, hcur⟩`, and `InnerLoopInv` holds at `rIdx + 1`. -/
structure InnerStepPost {r nTmp j rIdx : ℕ} (c : SubtreeLoopCtx h)
    (hjd : j ≤ (canonicalSchedule h).depth)
    (hcur : subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j + rIdx <
      (canonicalSchedule h).numNodes j)
    (frontier : Fin r) (h10 : 10 ≤ nTmp) (tmp : Fin nTmp → Fin r)
    (x zLv z z' yEnd : Data r) (memY : ℕ → ℕ) (σ₀ : Equiv.Perm (Fin c.len)) : Prop where
  /-- The two-instruction `Code .standard` tail reaches `yEnd` from `z'` within `2` steps. -/
  exec : ExecWithin (B := .standard) c.w
    (.seq (.op (.copy (tmp ⟨8, by omega⟩) (tmp ⟨9, h10⟩)))
      (.op (.bin .add (tmp ⟨6, by omega⟩) (tmp ⟨6, by omega⟩) (tmp ⟨0, by omega⟩)))) z' yEnd 2
  /-- The level-`j` seed row of `yEnd.mem` updates `z.mem` strictly at `⟨baseJ + rIdx, hcur⟩`. -/
  seed_row :
    let P := canonicalSchedule h
    let cur := subtreeBase P c.lvl0 c.u₀.val j + rIdx
    (c.seeds yEnd.mem).seed j hjd =
      Function.update ((c.seeds z.mem).seed j hjd) ⟨cur, hcur⟩
        (extractNodeSeed P j (canonicalTreeLayout h c.w c.base).mm.streamBase
          (seedNodeBitOff P c.useAlt j cur) P.cap c.w memY)
  /-- The inner-loop invariant holds on `yEnd` at `rIdx + 1`. -/
  inv : InnerLoopInv c frontier (by omega) tmp x zLv σ₀ hjd (rIdx + 1) yEnd

private theorem work_step_frame {lo hi : ℕ} (c : SubtreeLoopCtx h) (hU : U ≤ 2 ^ c.w)
    (hlen_max : c.len ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hlo_hi : lo ≤ hi) (hhi_len : hi ≤ c.len)
    {mem₀ memZ memY mem' : ℕ → ℕ}
    (hbf : SubtreeBitFrame h c.w c.base c.lvl0 c.u₀ c.useAlt mem₀ memY)
    (htup_y : ∀ idx < c.len,
      readItemTuple (canonicalItemBuf h c.w c.base) memY idx =
        readItemTuple (canonicalItemBuf h c.w c.base) memZ idx)
    (hdisj :
      let P := canonicalSchedule h
      let ib := canonicalItemBuf h c.w c.base
      ∀ off width, off < layoutTotalBits h →
        (off + width ≤ itemSlotBitOff ib lo ∨ itemSlotBitOff ib (lo + (hi - lo)) ≤ off) →
        (off + width ≤ workBucketCntOffOf P ∨ workRootPrefOffOf P ≤ off) →
        (off + width ≤ workRadixArrOffOf P ∨ workRadixTmpOffOf P ≤ off) →
        readBitsAt ib.streamBase off width c.w mem' =
          readBitsAt ib.streamBase off width c.w memY) :
    c.seeds mem' = c.seeds memY ∧
    SubtreeBitFrame h c.w c.base c.lvl0 c.u₀ c.useAlt mem₀ mem' ∧
    ∀ idx < c.len, (idx < lo ∨ hi ≤ idx) →
      readItemTuple (canonicalItemBuf h c.w c.base) mem' idx =
        readItemTuple (canonicalItemBuf h c.w c.base) memZ idx := by
  obtain ⟨-, -, haw, hwa, hat, hti, -, hcp, hpt⟩ := workspace_chain h
  have hhi_end := workSubtreeItemsOffOf_add_mul_le_workBucketCntOffOf (canonicalSchedule h)
    (hhi_len.trans hlen_max)
  refine ⟨extractAllSeeds_congr_nonseed h hU fun pos _ hhi => ?_,
    fun pos hp hw hs => (hdisj pos 1 hp ?_
      (hw.imp_left fun ha => by omega) (hw.imp_right fun hb => by omega)).trans (hbf pos hp hw hs),
    fun idx hidx hout => (readItemTuple_congr fun off width h1 h2 => ?_).trans (htup_y idx hidx)⟩
  · have hp_w : pos < waitRegionOffOf (canonicalSchedule h) := by split_ifs at hhi <;> omega
    refine hdisj pos 1 (by omega) (Or.inl ?_) (Or.inl (by omega)) (Or.inl (by omega))
    dsimp only [itemSlotBitOff, canonicalItemBuf]
    omega
  · dsimp only [itemSlotBitOff, canonicalItemBuf]
    rw [Nat.add_sub_of_le hlo_hi]
    exact hw.imp (fun ha => by omega) (fun hb => by omega)
  · dsimp only [itemSlotBitOff, itemDoneBitOff, canonicalItemBuf] at h1 h2
    have hslot := workSubtreeItemsOffOf_add_mul_le_workBucketCntOffOf (canonicalSchedule h)
      (Nat.succ_le_of_lt (hidx.trans_le hlen_max))
    rw [Nat.succ_mul] at hslot
    refine hdisj off width (by omega) ?_ (Or.inl (by omega)) (Or.inr (by omega))
    dsimp only [itemSlotBitOff, canonicalItemBuf]
    rw [Nat.add_sub_of_le hlo_hi]
    rcases hout with hlt_lo | hge_hi
    · exact Or.inl (by stride_omega)
    · exact Or.inr (by stride_omega)

private theorem finishInnerStep_common {r nTmp j rIdx : ℕ} (c : SubtreeLoopCtx h) (hU : U ≤ 2 ^ c.w)
    (hjd : j ≤ (canonicalSchedule h).depth)
    (hcur : subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j + rIdx <
      (canonicalSchedule h).numNodes j)
    {frontier : Fin r} (h10 : 10 ≤ nTmp) {tmp : Fin nTmp → Fin r}
    (htmp : Function.Injective tmp) (htf : ∀ j', tmp j' ≠ frontier)
    {x zLv z z' : Data r} {memY : ℕ → ℕ} {σ₀ : Equiv.Perm (Fin c.len)}
    (hInv : InnerLoopInv c frontier (by omega) tmp x zLv σ₀ hjd rIdx z)
    (hy : PostSampleProps c hjd rIdx hcur σ₀ x.mem zLv.mem z.mem memY)
    (hy_good :
      let P := canonicalSchedule h
      let cur := subtreeBase P c.lvl0 c.u₀.val j + rIdx
      P.IsGoodNodeSeed j
        (extractNodeSeed P j (canonicalTreeLayout h c.w c.base).mm.streamBase
          (seedNodeBitOff P c.useAlt j cur) P.cap c.w memY)
        ((c.seeds zLv.mem).primSetAt c.S j hjd ⟨cur, hcur⟩))
    (hseeds : c.seeds z'.mem = c.seeds memY)
    (hbf' : SubtreeBitFrame h c.w c.base c.lvl0 c.u₀ c.useAlt x.mem z'.mem)
    (htup_out : ∀ idx < c.len,
      (idx < c.levelCut zLv.mem σ₀ hjd rIdx ∨ c.levelCut zLv.mem σ₀ hjd (rIdx + 1) ≤ idx) →
      readItemTuple (canonicalItemBuf h c.w c.base) z'.mem idx =
        readItemTuple (canonicalItemBuf h c.w c.base) z.mem idx)
    (hclmul : ClmulTabRep (canonicalTreeLayout h c.w c.base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) c.w z'.mem)
    (hmem : ∀ a < x.regs frontier, a ∉ c.modSet → z'.mem a = z.mem a)
    (hregs : InnerLoopRegs c frontier (by omega) tmp x j rIdx z')
    (hr_hi : z'.regs (tmp ⟨9, h10⟩) = c.levelCut zLv.mem σ₀ hjd (rIdx + 1))
    (hbuf :
      let P := canonicalSchedule h
      let baseJ := subtreeBase P c.lvl0 c.u₀.val j
      let cut := c.levelCut zLv.mem σ₀ hjd (rIdx + 1)
      let g := c.seeds memY
      let ib := canonicalItemBuf h c.w c.base
      ∃ σr : Equiv.Perm (Fin c.len),
        (∀ k : Fin c.len, cut ≤ k.val → σr k = σ₀ k) ∧
        if hlt : j < P.depth then
          (∀ k₁ k₂ : Fin c.len, k₁.val ≤ k₂.val → k₂.val < cut →
            (g.nodeAt (j + 1) hlt (c.origKey (σr k₁))).val ≤
              (g.nodeAt (j + 1) hlt (c.origKey (σr k₂))).val) ∧
          ∀ k : Fin c.len, k.val < cut →
            (g.nodeAt (j + 1) hlt (c.origKey (σr k))).val <
              (baseJ + (rIdx + 1)) * 2 ^ P.branchBits j ∧
            PrimTupAt g hlt (readItemTuple ib z'.mem k.val) (c.origKey (σr k)) (c.origTags (σr k))
        else
          σr = σ₀ ∧
          ∀ k : Fin c.len, k.val < cut →
            LeafTupAt g (readItemTuple ib z'.mem k.val) (c.origKey (σ₀ k)) (c.origTags (σ₀ k))) :
    InnerStepPost c hjd hcur frontier h10 tmp x zLv z z'
      ((z'.set (tmp ⟨8, by omega⟩) (c.levelCut zLv.mem σ₀ hjd (rIdx + 1))).set
        (tmp ⟨6, by omega⟩) (rIdx + 1)) memY σ₀ := by
  let P := canonicalSchedule h
  let cur := subtreeBase P c.lvl0 c.u₀.val j + rIdx
  let hi := c.levelCut zLv.mem σ₀ hjd (rIdx + 1)
  have hlo_hi : c.levelCut zLv.mem σ₀ hjd rIdx ≤ hi :=
    sliceCut_mono _ (Nat.add_le_add_left (Nat.le_succ rIdx) _)
  have hfit_hi : Fits c.w hi := lt_of_eq_of_lt hr_hi.symm (hregs.bounded.1 (tmp ⟨9, h10⟩))
  have hfit_r1 : Fits c.w (rIdx + 1) := by
    have hnn := ((canonicalSchedule h).numNodes_le_cap hjd).trans_eq (canonicalSchedule_cap h)
    have ⟨hn2, h2nU⟩ := And.intro h.two_le_n h.two_mul_n_le_univ
    exact show rIdx + 1 < 2 ^ c.w by omega
  have h68 : tmp ⟨6, by omega⟩ ≠ tmp ⟨8, by omega⟩ := tmp_ne htmp 6 8 (by decide)
  have hadd : (Op.bin .add (tmp ⟨6, by omega⟩) (tmp ⟨6, by omega⟩) (tmp ⟨0, by omega⟩)).eval c.w
      (z'.set (tmp ⟨8, by omega⟩) hi) =
      some ((z'.set (tmp ⟨8, by omega⟩) hi).set (tmp ⟨6, by omega⟩) (rIdx + 1)) := by
    have h08 : tmp ⟨0, by omega⟩ ≠ tmp ⟨8, by omega⟩ := tmp_ne htmp 0 8 (by decide)
    rw [Op.eval_bin]
    update_simp [h68, h08]
    rw [hregs.r_idx, hregs.r_one]
    exact Data.put_of_fits hfit_r1
  have hslot (a : ℕ) (ha : a < 6) : ((z'.set (tmp ⟨8, by omega⟩) hi).set (tmp ⟨6, by omega⟩)
      (rIdx + 1)).regs (tmp ⟨a, by omega⟩) = z'.regs (tmp ⟨a, by omega⟩) :=
    set_two_regs_ne z' (tmp_ne htmp a 8 (by omega)) (tmp_ne htmp a 6 (by omega))
  have hrow := hy.seed_row
  dsimp only at hrow
  have hne_lv (i : ℕ) (hi_l : i ≤ P.depth) (v : Fin (P.numNodes i)) (hij : i ≠ j) :=
    (hy.seed_ne i hi_l v hij).trans (hInv.seed_ne i hi_l v hij)
  refine ⟨ExecWithin.seq (T₁ := 1) (T₂ := 1)
      (ExecWithin.op (congrArg (fun v => some (z'.set (tmp ⟨8, by omega⟩) v)) hr_hi))
      (ExecWithin.op hadd), (congrArg (fun s => s.seed j hjd) hseeds).trans hrow,
    ⟨⟨(hregs.bounded.set hfit_hi).set hfit_r1, by update_simp [htf] using hregs.frontier_eq,
      fun i hif hnt => by update_simp [hnt] using hregs.regs_eq i hif hnt,
      (hslot 0 (by decide)).trans hregs.r_one, (hslot 1 (by decide)).trans hregs.r_depth1,
      (hslot 2 (by decide)).trans hregs.r_j, (hslot 3 (by decide)).trans hregs.r_baseJ,
      (hslot 4 (by decide)).trans hregs.r_subCnt, (hslot 5 (by decide)).trans hregs.r_isInner,
      by update_simp⟩, by update_simp [h68],
    hclmul, fun a ha hna => (hmem a ha hna).trans (hInv.mem_frame a ha hna), hbf',
    fun i hi_l v hij => (congrArg (fun s => s.seed i hi_l v) hseeds).trans (hne_lv i hi_l v hij),
    fun v hv => ?_, fun r' hr' hbr' => ?_,
    fun k hk => (htup_out k.val k.isLt (Or.inr hk)).trans (hInv.rem_tup k (hlo_hi.trans hk)),
    ?_⟩⟩
  · have hnv : v ≠ ⟨cur, hcur⟩ := fun he => by
      have : v.val = subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j + rIdx :=
        congrArg Fin.val he
      omega
    rw [Data.set_mem, Data.set_mem, hseeds, hrow, Function.update_of_ne hnv]
    exact hInv.seed_j_off v (hv.imp_right fun hge => by omega)
  · rw [Data.set_mem, Data.set_mem, hseeds, hrow]
    by_cases heq : r' = rIdx
    · subst r'
      rw [Function.update_self, SeedAssignment.primSetAt_congr_ancestors (s₁ := c.seeds memY)
        (s₂ := c.seeds zLv.mem) c.S hjd _ (fun m hm => hne_lv m (hm.le.trans hjd) _ hm.ne)]
      exact hy_good
    · have hnv : (⟨subtreeBase P c.lvl0 c.u₀.val j + r', hbr'⟩ : Fin (P.numNodes j)) ≠
          ⟨cur, hcur⟩ := fun he => heq (Nat.add_left_cancel (congrArg Fin.val he))
      rw [Function.update_of_ne hnv, SeedAssignment.primSetAt_congr_ancestors (s₁ := c.seeds memY)
        (s₂ := c.seeds z.mem) c.S hjd _ (fun m hm => hy.seed_ne m (hm.le.trans hjd) _ hm.ne)]
      exact hInv.good_lt r' (by omega) hbr'
  · dsimp only
    rw [Data.set_mem, Data.set_mem, hseeds]
    exact hbuf

private theorem routed_prefix_step {P : TreeSchedule} {len j cur lo hi : ℕ}
    {ib : ItemBufEnv} {gZ gY : P.SeedAssignment} {memZ memY mem' : ℕ → ℕ}
    {origKey : Fin len → Fin P.paddedUniv} {origTags : Fin len → ℕ × ℕ}
    {σ₀ σr : Equiv.Perm (Fin len)}
    (h1j : 1 ≤ j) (hlt : j < P.depth) (hcur : cur < P.numNodes j)
    (hlo_hi : lo ≤ hi) (hhi_len : hi ≤ len)
    {gNew : P.NodeSeed j}
    (hrow : gY.seed j hlt.le = Function.update (gZ.seed j hlt.le) ⟨cur, hcur⟩ gNew)
    (hne : ∀ (i : ℕ) (hi_l : i ≤ P.depth) (v : Fin (P.numNodes i)),
      i ≠ j → gY.seed i hi_l v = gZ.seed i hi_l v)
    (hσr_rem : ∀ k : Fin len, lo ≤ k.val → σr k = σ₀ k)
    (hmono_lt : ∀ k₁ k₂ : Fin len, k₁.val ≤ k₂.val → k₂.val < lo →
      (gZ.nodeAt (j + 1) hlt (origKey (σr k₁))).val ≤
        (gZ.nodeAt (j + 1) hlt (origKey (σr k₂))).val)
    (htup_lt : ∀ k : Fin len, k.val < lo →
      (gZ.nodeAt (j + 1) hlt (origKey (σr k))).val < cur * 2 ^ P.branchBits j ∧
      PrimTupAt gZ hlt (readItemTuple ib memZ k.val) (origKey (σr k)) (origTags (σr k)))
    (htup_out : ∀ idx < len, (idx < lo ∨ hi ≤ idx) →
      readItemTuple ib mem' idx = readItemTuple ib memZ idx)
    (htags_sl : ∀ i : Fin (hi - lo),
      let t := readItemTuple ib memY (lo + i.val)
      (t.f4, t.f5) = origTags (σ₀ ⟨lo + i.val, (Nat.add_lt_of_lt_sub' i.isLt).trans_le hhi_len⟩))
    (π : Equiv.Perm (Fin (hi - lo)))
    (hπ_mono : ∀ i₁ i₂ : Fin (hi - lo), (π i₁).val ≤ (π i₂).val →
      (gY.nodeAt (j + 1) hlt
        (origKey (σ₀ ⟨lo + i₁.val, (Nat.add_lt_of_lt_sub' i₁.isLt).trans_le hhi_len⟩))).val ≤
      (gY.nodeAt (j + 1) hlt
        (origKey (σ₀ ⟨lo + i₂.val, (Nat.add_lt_of_lt_sub' i₂.isLt).trans_le hhi_len⟩))).val)
    (hπ_tup : ∀ i : Fin (hi - lo),
      let xk := origKey (σ₀ ⟨lo + i.val, (Nat.add_lt_of_lt_sub' i.isLt).trans_le hhi_len⟩)
      cur * 2 ^ P.branchBits j ≤ (gY.nodeAt (j + 1) hlt xk).val ∧
      (gY.nodeAt (j + 1) hlt xk).val < (cur + 1) * 2 ^ P.branchBits j ∧
      readItemTuple ib mem' (lo + (π i).val) =
        { readItemTuple ib memY (lo + i.val) with
          f0 := primXL (gY.primCoordAt (j + 1) hlt xk).2
          f1 := primXR (gY.primCoordAt (j + 1) hlt xk).2
          f2 := (gY.quotAt j h1j hlt.le xk).val
          f3 := (gY.nodeAt (j + 1) hlt xk).val }) :
    ∃ σNext : Equiv.Perm (Fin len),
      (∀ k : Fin len, hi ≤ k.val → σNext k = σ₀ k) ∧
      (∀ k₁ k₂ : Fin len, k₁.val ≤ k₂.val → k₂.val < hi →
        (gY.nodeAt (j + 1) hlt (origKey (σNext k₁))).val ≤
          (gY.nodeAt (j + 1) hlt (origKey (σNext k₂))).val) ∧
      ∀ k : Fin len, k.val < hi →
        (gY.nodeAt (j + 1) hlt (origKey (σNext k))).val < (cur + 1) * 2 ^ P.branchBits j ∧
        PrimTupAt gY hlt (readItemTuple ib mem' k.val)
          (origKey (σNext k)) (origTags (σNext k)) := by
  have hlo_add : lo + (hi - lo) = hi := Nat.add_sub_of_le hlo_hi
  have hlo_le : lo + (hi - lo) ≤ len := hlo_add.le.trans hhi_len
  let σNext := (spliceSlicePerm lo (hi - lo) hlo_le π.symm).trans σr
  have hσ_out (k : Fin len) (hk : k.val < lo ∨ hi ≤ k.val) : σNext k = σr k :=
    congrArg (fun q => σr q)
      (spliceSlicePerm_apply_of_not_mem lo (hi - lo) hlo_le π.symm (k := k) (by omega))
  have hσ_mid (k : Fin len) (h1 : lo ≤ k.val) (h2 : k.val < hi) :
      σNext k = σ₀ ⟨lo + (π.symm ⟨k.val - lo, Nat.sub_lt_sub_right h1 h2⟩).val,
        (Nat.add_lt_of_lt_sub' (Fin.isLt _)).trans_le hhi_len⟩ := by
    rw [← hσr_rem _ (Nat.le_add_right _ _)]
    exact congrArg (fun q => σr q) (Fin.ext (spliceSlicePerm_apply_of_mem lo (hi - lo) hlo_le
      π.symm (k := k) ⟨h1, h2.trans_eq hlo_add.symm⟩))
  have hp_lt (k : Fin len) (hk : k.val < lo) :
      gY.primCoordAt (j + 1) hlt (origKey (σr k)) =
        gZ.primCoordAt (j + 1) hlt (origKey (σr k)) := by
    have hn_lt : (gZ.nodeAt j hlt.le (origKey (σr k))).val < cur := by
      rw [← gZ.parentNode_nodeAt hlt, P.parentNode_val]
      exact Nat.div_lt_of_lt_mul ((htup_lt k hk).1.trans_eq (Nat.mul_comm _ _))
    have hnv : gZ.nodeAt j hlt.le (origKey (σr k)) ≠ ⟨cur, hcur⟩ :=
      fun he => Nat.ne_of_lt hn_lt (congrArg Fin.val he)
    exact ((SeedAssignment.primCoordAt_congr_ancestors (s₁ := gZ) (s₂ := gY) hlt
      (gZ.nodeAt (j + 1) hlt (origKey (σr k))) (fun m hm => by
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hml | rfl
        · exact (hne m (hml.le.trans hlt.le) _ hml.ne).symm
        · rw [gZ.ancestorAt_nodeAt hm.le hlt, hrow, Function.update_of_ne hnv]) _).2 rfl).symm
  have hn_lt_eq (k : Fin len) (hk : k.val < lo) :
      (gY.nodeAt (j + 1) hlt (origKey (σNext k))).val =
        (gZ.nodeAt (j + 1) hlt (origKey (σr k))).val := by
    rw [hσ_out k (Or.inl hk)]
    exact congrArg (fun p => p.1.val) (hp_lt k hk)
  refine ⟨σNext, fun k hk => (hσ_out k (Or.inr hk)).trans (hσr_rem k (hlo_hi.trans hk)),
    fun k₁ k₂ hle hk2 => ?_, fun k hk => ?_⟩
  · by_cases hk1 : k₁.val < lo
    · by_cases hk2' : k₂.val < lo
      · exact (hn_lt_eq k₁ hk1).le.trans ((hmono_lt k₁ k₂ hle hk2').trans (hn_lt_eq k₂ hk2').ge)
      · rw [hn_lt_eq k₁ hk1, hσ_mid k₂ (Nat.le_of_not_lt hk2') hk2]
        exact (htup_lt k₁ hk1).1.le.trans (hπ_tup _).1
    · rw [hσ_mid k₁ (Nat.le_of_not_lt hk1) (hle.trans_lt hk2),
        hσ_mid k₂ ((Nat.le_of_not_lt hk1).trans hle) hk2]
      refine hπ_mono _ _ ?_
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact Nat.sub_le_sub_right hle lo
  · by_cases hk_lo : k.val < lo
    · refine ⟨(hn_lt_eq k hk_lo).trans_lt
        ((htup_lt k hk_lo).1.trans_le (by stride_omega [Nat.le_succ cur])), ?_⟩
      rw [hσ_out k (Or.inl hk_lo)]
      exact primTupAt_congr (htup_out k.val k.isLt (Or.inl hk_lo)) (hp_lt k hk_lo)
        (fun _ => quotAt_eq_of_lt h1j hlt.le (fun m hm v => hne m (hm.le.trans hlt.le) v hm.ne) _)
        (htup_lt k hk_lo).2
    · have hge := Nat.le_of_not_lt hk_lo
      let i₀ : Fin (hi - lo) := π.symm ⟨k.val - lo, Nat.sub_lt_sub_right hge hk⟩
      have hidx : lo + (π i₀).val = k.val :=
        Eq.trans (congrArg (fun q : Fin (hi - lo) => lo + q.val)
          (π.apply_symm_apply ⟨k.val - lo, Nat.sub_lt_sub_right hge hk⟩)) (Nat.add_sub_of_le hge)
      obtain ⟨-, hbd_hi, ht_rt⟩ := hπ_tup i₀
      rw [hidx] at ht_rt
      rw [hσ_mid k hge hk, ht_rt]
      exact ⟨hbd_hi, rfl, rfl, fun _ => rfl, rfl, htags_sl i₀⟩

/-- Inner-level (`1 ≤ j < depth`) loop-step transition: after `PostSampleProps` and
`RouteNodeSlicePost` into `memoryState frontier zRt`, establishes `InnerStepPost` to the state with
slot `8` set to `c.levelCut zLv.mem σ₀ hlt.le (rIdx + 1)` and slot `6` set to `rIdx + 1`. -/
theorem finishInnerStep_pos {r nTmp j rIdx : ℕ} (c : SubtreeLoopCtx h) (hU : U ≤ 2 ^ c.w)
    (hlen_max : c.len ≤ workMaxSubtreeItems (canonicalSchedule h))
    (h1j : 1 ≤ j) (hlt : j < (canonicalSchedule h).depth)
    (hcur : subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j + rIdx <
      (canonicalSchedule h).numNodes j)
    {frontier : Fin r} (h10 : 10 ≤ nTmp) {tmp : Fin nTmp → Fin r}
    (htmp : Function.Injective tmp) (htf : ∀ j', tmp j' ≠ frontier)
    {x zLv z zRt : Data r} {s₁ : Memory.State} {σ₀ : Equiv.Perm (Fin c.len)}
    (hInv : InnerLoopInv c frontier (by omega) tmp x zLv σ₀ hlt.le rIdx z)
    (hy : PostSampleProps c hlt.le rIdx hcur σ₀ x.mem zLv.mem z.mem s₁.mem)
    (hy_good :
      let P := canonicalSchedule h
      let cur := subtreeBase P c.lvl0 c.u₀.val j + rIdx
      P.IsGoodNodeSeed j
        (extractNodeSeed P j (canonicalTreeLayout h c.w c.base).mm.streamBase
          (seedNodeBitOff P c.useAlt j cur) P.cap c.w s₁.mem)
        ((c.seeds zLv.mem).primSetAt c.S j hlt.le ⟨cur, hcur⟩))
    (hrt :
      let lo := c.levelCut zLv.mem σ₀ hlt.le rIdx
      let hi := c.levelCut zLv.mem σ₀ hlt.le (rIdx + 1)
      RouteNodeSlicePost h c.w c.base j (subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j + rIdx)
        lo (hi - lo) c.useAlt h1j hlt
        (fun i => c.origKey (σ₀ ⟨lo + i.val,
          (Nat.add_lt_of_lt_sub' i.isLt).trans_le (sliceCut_le_len _ _)⟩))
        s₁ (memoryState frontier zRt))
    (hmem : ∀ a < x.regs frontier, a ∉ c.modSet → zRt.mem a = z.mem a)
    (hregs : InnerLoopRegs c frontier (by omega) tmp x j rIdx zRt)
    (hr_hi : zRt.regs (tmp ⟨9, h10⟩) = c.levelCut zLv.mem σ₀ hlt.le (rIdx + 1)) :
    InnerStepPost c hlt.le hcur frontier h10 tmp x zLv z zRt
      ((zRt.set (tmp ⟨8, by omega⟩) (c.levelCut zLv.mem σ₀ hlt.le (rIdx + 1))).set
        (tmp ⟨6, by omega⟩) (rIdx + 1)) s₁.mem σ₀ := by
  have hlo_hi := sliceCut_mono
    (fun k => ((c.seeds zLv.mem).nodeAt j hlt.le (c.origKey (σ₀ k))).val)
    (Nat.add_le_add_left (Nat.le_succ rIdx) (subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j))
  obtain ⟨hseeds, hbf', htup_out⟩ := work_step_frame c hU hlen_max hlo_hi (sliceCut_le_len _ _)
    hy.bit_frame hy.tup_eq hrt.bit_frame
  refine finishInnerStep_common c hU hlt.le hcur h10 htmp htf hInv hy hy_good hseeds hbf'
    htup_out hrt.clmul hmem hregs hr_hi ?_
  obtain ⟨σr, hσr_rem, hdone⟩ := hInv.buf
  rw [dite_eq_left hlt] at hdone
  obtain ⟨π, hπ_mono, hπ_tup⟩ := hrt.routed
  obtain ⟨σNext, hrem', hmono', htup'⟩ := routed_prefix_step h1j hlt hcur hlo_hi
    (sliceCut_le_len _ _) hy.seed_row hy.seed_ne hσr_rem hdone.1 hdone.2 htup_out
    (fun i => (hy.slice_tup i).tags_eq) π hπ_mono hπ_tup
  refine ⟨σNext, hrem', ?_⟩
  rw [dite_eq_left hlt]
  exact ⟨hmono', htup'⟩

/-- Leaf-level (`j = depth`) loop-step transition: after `PostSampleProps` and `CompressLeafPost`
into `memoryState frontier zCl`, establishes `InnerStepPost` to the state with slot `8` set to
`c.levelCut zLv.mem σ₀ le_rfl (rIdx + 1)` and slot `6` set to `rIdx + 1`. -/
theorem finishInnerStep_neg {r nTmp rIdx : ℕ} (c : SubtreeLoopCtx h) (hU : U ≤ 2 ^ c.w)
    (hlen_max : c.len ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hcur : subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val (canonicalSchedule h).depth + rIdx <
      (canonicalSchedule h).numNodes (canonicalSchedule h).depth)
    {frontier : Fin r} (h10 : 10 ≤ nTmp) {tmp : Fin nTmp → Fin r}
    (htmp : Function.Injective tmp) (htf : ∀ j', tmp j' ≠ frontier)
    {x zLv z zCl : Data r} {s₁ : Memory.State} {σ₀ : Equiv.Perm (Fin c.len)}
    (hmono : ∀ k₁ k₂ : Fin c.len, k₁.val ≤ k₂.val →
      ((c.seeds zLv.mem).nodeAt (canonicalSchedule h).depth le_rfl (c.origKey (σ₀ k₁))).val ≤
        ((c.seeds zLv.mem).nodeAt (canonicalSchedule h).depth le_rfl (c.origKey (σ₀ k₂))).val)
    (hInv : InnerLoopInv c frontier (by omega) tmp x zLv σ₀ le_rfl rIdx z)
    (hy : PostSampleProps c le_rfl rIdx hcur σ₀ x.mem zLv.mem z.mem s₁.mem)
    (hy_good :
      let P := canonicalSchedule h
      let cur := subtreeBase P c.lvl0 c.u₀.val P.depth + rIdx
      P.IsGoodNodeSeed P.depth
        (extractNodeSeed P P.depth (canonicalTreeLayout h c.w c.base).mm.streamBase
          (seedNodeBitOff P c.useAlt P.depth cur) P.cap c.w s₁.mem)
        ((c.seeds zLv.mem).primSetAt c.S P.depth le_rfl ⟨cur, hcur⟩))
    (hcl :
      let lo := c.levelCut zLv.mem σ₀ le_rfl rIdx
      let hi := c.levelCut zLv.mem σ₀ le_rfl (rIdx + 1)
      CompressLeafPost h c.w c.base lo (hi - lo) c.useAlt
        (fun i => c.origKey (σ₀ ⟨lo + i.val,
          (Nat.add_lt_of_lt_sub' i.isLt).trans_le (sliceCut_le_len _ _)⟩))
        s₁ (memoryState frontier zCl))
    (hmem : ∀ a < x.regs frontier, a ∉ c.modSet → zCl.mem a = z.mem a)
    (hregs : InnerLoopRegs c frontier (by omega) tmp x (canonicalSchedule h).depth rIdx zCl)
    (hr_hi : zCl.regs (tmp ⟨9, h10⟩) = c.levelCut zLv.mem σ₀ le_rfl (rIdx + 1)) :
    InnerStepPost c le_rfl hcur frontier h10 tmp x zLv z zCl
      ((zCl.set (tmp ⟨8, by omega⟩) (c.levelCut zLv.mem σ₀ le_rfl (rIdx + 1))).set
        (tmp ⟨6, by omega⟩) (rIdx + 1)) s₁.mem σ₀ := by
  let P := canonicalSchedule h
  let cur := subtreeBase P c.lvl0 c.u₀.val P.depth + rIdx
  let lo := c.levelCut zLv.mem σ₀ le_rfl rIdx
  let hi := c.levelCut zLv.mem σ₀ le_rfl (rIdx + 1)
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hlo_hi : lo ≤ hi := sliceCut_mono _ (Nat.add_le_add_left (Nat.le_succ rIdx) _)
  have hhi_len : hi ≤ c.len := sliceCut_le_len _ _
  obtain ⟨hseeds, hbf', htup_out⟩ := work_step_frame c hU hlen_max hlo_hi hhi_len
    hy.bit_frame hy.tup_eq (fun off width hoff hsi _ _ => hcl.bit_frame off width hoff hsi)
  refine finishInnerStep_common c hU le_rfl hcur h10 htmp htf hInv hy hy_good hseeds hbf'
    htup_out hcl.clmul hmem hregs hr_hi ?_
  obtain ⟨_, -, hdone⟩ := hInv.buf
  rw [dite_eq_right (Nat.lt_irrefl _)] at hdone
  refine ⟨σ₀, fun _ _ => rfl, ?_⟩
  rw [dite_eq_right (Nat.lt_irrefl _)]
  refine ⟨rfl, fun k hk => ?_⟩
  by_cases hk_lo : k.val < lo
  · have hfk_lt := (lt_sliceCut_iff hmono k cur).mp hk_lo
    have hn_z := congrArg Prod.fst (primCoordAt_eq_of_lt le_rfl
      (fun m hm v => hInv.seed_ne m hm.le v hm.ne) (c.origKey (σ₀ k)))
    have hnv : (c.seeds z.mem).nodeAt P.depth le_rfl (c.origKey (σ₀ k)) ≠ ⟨cur, hcur⟩ :=
      fun he => Nat.ne_of_lt (lt_of_eq_of_lt (congrArg Fin.val hn_z) hfk_lt) (congrArg Fin.val he)
    have hrow := hy.seed_row
    dsimp only at hrow
    have hlc := SeedAssignment.levelCoordEquiv_congr_ancestors (s₁ := c.seeds z.mem)
      (s₂ := c.seeds s₁.mem) h1d le_rfl
      ((c.seeds z.mem).nodeAt P.depth le_rfl (c.origKey (σ₀ k)))
      (fun m hm => by
        rcases Nat.lt_or_eq_of_le hm with hml | rfl
        · exact (hy.seed_ne m hml.le _ hml.ne).symm
        · rw [P.ancestorAt_refl, hrow, Function.update_of_ne hnv]) _ rfl
    have hn_yz := congrArg Prod.fst (primCoordAt_eq_of_lt le_rfl
      (fun m hm v => hy.seed_ne m hm.le v hm.ne) (c.origKey (σ₀ k)))
    have htk := hdone.2 k hk_lo
    have hto := htup_out k.val k.isLt (Or.inl hk_lo)
    exact ⟨(congrArg ItemTuple.f0 hto).trans (htk.f0_eq.trans
        (congrArg (fun q => q.id.val) hlc)),
      (congrArg ItemTuple.f2 hto).trans (htk.f2_eq.trans
        (congrArg (fun q => q.quot.val) hlc)),
      (congrArg ItemTuple.f3 hto).trans (htk.f3_eq.trans (congrArg Fin.val hn_yz.symm)),
      (congrArg (fun t => (t.f4, t.f5)) hto).trans htk.tags_eq⟩
  · have hge := Nat.le_of_not_lt hk_lo
    let i₀ : Fin (hi - lo) := ⟨k.val - lo, Nat.sub_lt_sub_right hge hk⟩
    have hk_val : lo + i₀.val = k.val := Nat.add_sub_of_le hge
    have hk_eq : (⟨lo + i₀.val, (Nat.add_lt_of_lt_sub' i₀.isLt).trans_le hhi_len⟩ : Fin c.len) =
        k := Fin.ext hk_val
    have hci := hcl.compressed i₀
    have hti := hy.slice_tup i₀
    dsimp only at hci hti
    rw [hk_eq, hk_val] at hci hti
    exact ⟨congrArg ItemTuple.f0 hci, congrArg ItemTuple.f2 hci,
      (congrArg ItemTuple.f3 hci).trans hti.f3_eq,
      (congrArg (fun t => (t.f4, t.f5)) hci).trans hti.tags_eq⟩

/-- Outer-loop transition: from a completed `InnerLoopInv` at `rIdx = subtreeCount P c.lvl0 j`
and the closing cutoff `hcut_end`, setting slot `2` to `j + 1` establishes `OuterLoopInv` at
`j + 1` (deriving `Fits c.w (j + 1)` from `yIn`'s bounded slot `1`). -/
theorem finishOuterStep_inv {r nTmp j : ℕ} (c : SubtreeLoopCtx h)
    (h0j : c.lvl0 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    {frontier : Fin r} (h9 : 9 ≤ nTmp) {tmp : Fin nTmp → Fin r}
    (htmp : Function.Injective tmp) (htf : ∀ j', tmp j' ≠ frontier)
    {x zLv yIn : Data r} {σ₀ : Equiv.Perm (Fin c.len)}
    (hOuter : OuterLoopInv c frontier (by omega) tmp x j zLv)
    (hmono : ∀ k₁ k₂ : Fin c.len, k₁.val ≤ k₂.val →
      ((c.seeds zLv.mem).nodeAt j hjd (c.origKey (σ₀ k₁))).val ≤
        ((c.seeds zLv.mem).nodeAt j hjd (c.origKey (σ₀ k₂))).val)
    (hcut_end : c.levelCut zLv.mem σ₀ hjd (subtreeCount (canonicalSchedule h) c.lvl0 j) = c.len)
    (hy : InnerLoopInv c frontier h9 tmp x zLv σ₀ hjd
      (subtreeCount (canonicalSchedule h) c.lvl0 j) yIn) :
    OuterLoopInv c frontier (by omega) tmp x (j + 1) (yIn.set (tmp ⟨2, by omega⟩) (j + 1)) := by
  have hfit_j1 : Fits c.w (j + 1) :=
    lt_of_le_of_lt (Nat.succ_le_succ hjd)
      (lt_of_eq_of_lt hy.regs.r_depth1.symm (hy.regs.bounded.1 (tmp ⟨1, by omega⟩)))
  have h02 : tmp ⟨0, by omega⟩ ≠ tmp ⟨2, by omega⟩ := tmp_ne htmp 0 2 (by decide)
  have h12 : tmp ⟨1, by omega⟩ ≠ tmp ⟨2, by omega⟩ := tmp_ne htmp 1 2 (by decide)
  refine ⟨hy.regs.bounded.set hfit_j1,
    by update_simp [htf] using hy.regs.frontier_eq,
    fun i hif hnt => by update_simp [hnt] using hy.regs.regs_eq i hif hnt,
    by update_simp [h02] using hy.regs.r_one,
    by update_simp [h12] using hy.regs.r_depth1,
    by update_simp,
    hy.clmul, hy.mem_frame, hy.bit_frame, fun i hi v hnot => ?_, fun i hi hlt_j1 v hsub => ?_, ?_⟩
  · by_cases hij : i = j
    · subst i
      have hout : v.val < subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j ∨
          subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j +
            subtreeCount (canonicalSchedule h) c.lvl0 j ≤ v.val := by
        by_contra hm
        exact hnot ⟨Nat.lt_succ_self j,
          (inSubtree_iff_range (canonicalSchedule h) c.u₀ v).mpr ⟨h0j, by omega, by omega⟩⟩
      exact (hy.seed_j_off v hout).trans
        (hOuter.seed_off j hi v fun ⟨hlt', _⟩ => Nat.lt_irrefl j hlt')
    · exact (hy.seed_ne i hi v hij).trans
        (hOuter.seed_off i hi v fun ⟨hlt', hs⟩ => hnot ⟨Nat.lt_succ_of_lt hlt', hs⟩)
  · by_cases hij : i = j
    · subst i
      obtain ⟨-, hv_lo, hv_hi⟩ := (inSubtree_iff_range (canonicalSchedule h) c.u₀ v).mp hsub
      have hr_lt : v.val - subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j <
          subtreeCount (canonicalSchedule h) c.lvl0 j := by omega
      let baseJ := subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j
      have hv_eq : (⟨baseJ + (v.val - baseJ), lt_of_eq_of_lt (Nat.add_sub_of_le hv_lo) v.isLt⟩ :
          Fin ((canonicalSchedule h).numNodes j)) = v := Fin.ext (Nat.add_sub_of_le hv_lo)
      rw [← hv_eq]
      exact hy.good_lt (v.val - baseJ) hr_lt _
    · rw [Data.set_mem, hy.seed_ne i hi v hij, SeedAssignment.primSetAt_congr_ancestors
        (s₁ := c.seeds yIn.mem) (s₂ := c.seeds zLv.mem) c.S hi v
        (fun m hm => hy.seed_ne m (hm.le.trans hi) _ (by omega))]
      exact hOuter.seed_good i hi (by omega) v hsub
  · obtain ⟨σEnd, -, hdone⟩ := hy.buf
    rw [hcut_end] at hdone
    refine ⟨σEnd, ?_⟩
    by_cases hlt : j < (canonicalSchedule h).depth
    · rw [dite_eq_left hlt] at hdone
      rw [dite_eq_left (show j + 1 ≤ (canonicalSchedule h).depth from hlt)]
      exact ⟨fun k₁ k₂ hle => hdone.1 k₁ k₂ hle k₂.isLt, fun k => (hdone.2 k k.isLt).2⟩
    · rw [dite_eq_right hlt] at hdone
      rw [dite_eq_right (show ¬ j + 1 ≤ (canonicalSchedule h).depth from hlt)]
      obtain rfl : j = (canonicalSchedule h).depth := Nat.le_antisymm hjd (Nat.le_of_not_lt hlt)
      have hn_eq (k : Fin c.len) :
          (c.seeds yIn.mem).nodeAt (canonicalSchedule h).depth le_rfl (c.origKey (σ₀ k)) =
            (c.seeds zLv.mem).nodeAt (canonicalSchedule h).depth le_rfl (c.origKey (σ₀ k)) :=
        congrArg Prod.fst (primCoordAt_eq_of_lt le_rfl
          (fun m hm v => hy.seed_ne m hm.le v hm.ne) _)
      rw [hdone.1]
      exact ⟨fun k₁ k₂ hle => (congrArg Fin.val (hn_eq k₁)).le.trans
          ((hmono k₁ k₂ hle).trans (congrArg Fin.val (hn_eq k₂)).ge),
        fun k => hdone.2 k k.isLt⟩

end

/-! ## Section 6: Non-Vacuity Witnesses

Three closed, unconditional examples:
1. A concrete `2`-item `ItemBufEnv` (`f = [0, 1]`) exercising `checkItemNodeEq_val_eq_lt_hi` at
   `hiCur = 0`, `1`, and `2`.
2. A `ValidRegime` instance at `w = 2 * thresholdLogN 1 1` with `clmul` initialized via
   `initClmulTabGenProg`, exercising `outerTop_init_inv` → `outerSpan_init_inv` →
   `postSample_canonical_props` → `finishInnerStep_neg` → `finishOuterStep_inv` on an empty
   (`len = 0`, `S = ∅`) single-leaf subtree at `lvl0 = P.depth` (so its packed-item assertions are
   vacuous).
3. The same `ValidRegime` with the padded key set `P.paddedDom P.initPaddedDict`, a good level-`0`
   seed sampled into memory via `sampleNodeSeed_law`, and packed item tuples written via
   `writeItemTupleGenProg`, exercising `sliceItems_canonical_props` at `lvl0 = j = 1`,
   `u₀ = ⟨0, _⟩`, `rIdx = 0` to inhabit `SliceItemsProps` on a nonempty (`0 < hi - lo`),
   capacity-bounded (`len ≤ workMaxSubtreeItems P`), well-formed memory slice.

These examples do not exercise `levelDescTableRep_of_subtreeBitFrame`, `finishInnerStep_pos`
(inner-level routing), or `sliceItems_canonical_props` at `1 < j`. -/

private example :
    let mem : ℕ → ℕ := fun a => if a = 2 then 8 else 0
    (if (0 : ℕ) < 2 ∧ readBitsAt 0 (0 + 0 * 13 + 3 * 2) 2 8 mem = 0 then 1 else 0) = 1 ∧
    (if (1 : ℕ) < 2 ∧ readBitsAt 0 (0 + 1 * 13 + 3 * 2) 2 8 mem = 0 then 1 else 0) = 0 ∧
    (if (2 : ℕ) < 2 ∧ readBitsAt 0 (0 + 2 * 13 + 3 * 2) 2 8 mem = 0 then 1 else 0) = 0 := by
  intro mem
  let buf : ItemBufEnv := ⟨8, 0, 0, 2, 13⟩
  let f : Fin 2 → ℕ := Fin.val
  have hmono : ∀ k₁ k₂ : Fin 2, k₁.val ≤ k₂.val → f k₁ ≤ f k₂ := fun _ _ h => h
  have hc0 : sliceCut f 0 = 0 := sliceCut_eq_zero_of_all_ge fun _ => Nat.zero_le _
  have h01 : 0 < sliceCut f 1 := (lt_sliceCut_iff hmono 0 1).mpr Nat.one_pos
  have h11 : ¬ 1 < sliceCut f 1 := fun h => Nat.lt_irrefl 1 ((lt_sliceCut_iff hmono 1 1).mp h)
  have hf3 (k : Fin 2) : (readItemTuple buf mem k.val).f3 = f k := by
    rcases k with ⟨_ | _ | _, hk⟩
    · dsimp only [readItemTuple, itemSlotBitOff, buf, mem, f]
      decide
    · dsimp only [readItemTuple, itemSlotBitOff, buf, mem, f]
      decide
    · omega
  exact ⟨Eq.trans (checkItemNodeEq_val_eq_lt_hi (buf := buf) (curNode := 0) (hiCur := 0)
      hmono hc0.le (fun hlt => hf3 ⟨0, hlt⟩)) (ite_eq_left h01),
    Eq.trans (checkItemNodeEq_val_eq_lt_hi (buf := buf) (curNode := 0) (hiCur := 1)
      hmono (hc0.le.trans (Nat.zero_le 1)) (fun hlt => hf3 ⟨1, hlt⟩)) (ite_eq_right h11),
    Eq.trans (checkItemNodeEq_val_eq_lt_hi (buf := buf) (curNode := 0) (hiCur := 2)
      hmono (hc0.le.trans (Nat.zero_le 2)) (fun hlt => (Nat.lt_irrefl 2 hlt).elim))
      (ite_eq_right fun h => h11 (Nat.lt_trans Nat.one_lt_two h))⟩

private theorem isGoodNodeSeed_leaf_empty {P : TreeSchedule} {d : ℕ} (hd : d = P.depth)
    (s : P.NodeSeed d) : P.IsGoodNodeSeed d s ∅ := by
  cases s with
  | top _ => exact absurd P.two_le_depth (by omega)
  | inner hlt _ _ => exact absurd hlt (by omega)
  | leaf _ _ => exact fun _ ha => (Finset.notMem_empty _ ha).elim

private theorem witness_clmul_data :
    let L := thresholdLogN 1 1
    let w := 2 * L
    ∃ (h : ValidRegime (2 ^ w) 2 (2 ^ L) (2 ^ L) 1 1 1 1) (x : Data 13),
      Fits w 1 ∧ x.Bounded w ∧ x.regs 0 = totalSpaceWords h w ∧
      (∀ i : Fin 13, i ≠ 0 → x.regs i = 0) ∧
      ClmulTabRep (canonicalTreeLayout h w 0).dfs.sc.clmulBase
        (clmulChunkBits (canonicalSchedule h).cap) w x.mem := by
  intro L w
  have h2L : 2 ≤ 2 ^ L := (by decide : 2 ≤ 2 ^ 4).trans
    (Nat.pow_le_pow_right Nat.two_pos (ValidRegime.four_le_thresholdLogN 1 1))
  have hsq : (2 ^ L) ^ 2 = 2 ^ w :=
    (Nat.pow_mul 2 L 2).symm.trans (congrArg (2 ^ ·) (Nat.mul_comm L 2))
  have h : ValidRegime (2 ^ w) 2 (2 ^ L) (2 ^ L) 1 1 1 1 :=
    ⟨le_rfl, le_rfl, le_rfl, by decide, le_rfl, hsq.le.trans_eq (pow_one _).symm,
      (pow_one _).le.trans_eq hsq.symm, Nat.two_pow_pos L, le_rfl,
      Nat.le_mul_of_pos_right _ (Nat.log_pos Nat.one_lt_two h2L)⟩
  let P := canonicalSchedule h
  have hV : 2 ≤ 2 ^ w := h2L.trans (Nat.pow_le_pow_right Nat.two_pos (show L ≤ 2 * L by omega))
  let sp := totalSpaceWords h w
  obtain ⟨-, -, hsp_8⟩ := fits_layoutTotalBits_and_space h le_rfl hV
  have hsp_lt : sp < 2 ^ w := hsp_8.trans (validRegime_eight_mul_n_mul_w_lt_two_pow h le_rfl)
  obtain ⟨-, hs1_wf, hs1_cl⟩ := (initClmulTabGenProg_framedTriple (w := w)
    (clmulBase := (canonicalTreeLayout h w 0).dfs.sc.clmulBase) (b_tri := clmulChunkBits P.cap)
    (s₀ := ⟨fun _ => 0, sp⟩) ⟨hsp_lt, fun _ => Nat.two_pow_pos w⟩ (by
      dsimp only [sp, P, canonicalTreeLayout, DfsProbe.mkCanonicalDfsEnv, mkCanonicalScalars,
        totalSpaceWords, clmulWords]
      omega)).post
  let s₁ := (Memory.spec w).clientState ⟨fun _ => 0, sp⟩ (initClmulTabGenProg (clmulChunkBits P.cap,
    clmulLayout (canonicalTreeLayout h w 0).dfs.sc.clmulBase (clmulChunkBits P.cap) w))
  refine ⟨h, ⟨fun i => if i = 0 then sp else 0, s₁.mem⟩, lt_of_lt_of_le Nat.one_lt_two hV,
    ⟨fun i => ?_, hs1_wf.mem_fits⟩, rfl, fun _ hi => ite_eq_right hi, hs1_cl⟩
  by_cases hi : i = 0
  · exact lt_of_eq_of_lt (ite_eq_left hi) hsp_lt
  · exact lt_of_eq_of_lt (ite_eq_right hi) (Nat.two_pow_pos w)

private example :
    let L := thresholdLogN 1 1
    let w := 2 * L
    ∃ (h : ValidRegime (2 ^ w) 2 (2 ^ L) (2 ^ L) 1 1 1 1) (x y : Data 13),
      let P := canonicalSchedule h
      OuterLoopInv ⟨w, 0, P.depth, 0, 0, ⟨0, P.numNodes_pos P.depth⟩, ∅, Fin.elim0, Fin.elim0, ∅⟩
        0 (by decide) Fin.succ x (P.depth + 1) y := by
  intro L w
  obtain ⟨h, x, hfit1, hx_b, -, hx0, hcl⟩ := witness_clmul_data
  let P := canonicalSchedule h
  let c : SubtreeLoopCtx h :=
    ⟨w, 0, P.depth, 0, 0, ⟨0, P.numNodes_pos P.depth⟩, ∅, Fin.elim0, Fin.elim0, ∅⟩
  let tmp : Fin 12 → Fin 13 := Fin.succ
  have htmp : Function.Injective tmp := fun _ _ he => Fin.ext (Nat.succ.inj (congrArg Fin.val he))
  have htf : ∀ j' : Fin 12, tmp j' ≠ 0 := Fin.succ_ne_zero
  have hcnt1 : subtreeCount (canonicalSchedule h) c.lvl0 P.depth = 1 :=
    (congrArg ((2 : ℕ) ^ ·) (Nat.sub_self (P.cumBranchBits P.depth))).trans (Nat.pow_zero 2)
  have himg₀ : Finset.univ.image c.origKey = (c.seeds x.mem).activeAt c.S c.lvl0 le_rfl c.u₀ :=
    Finset.ext fun _ => ⟨fun hm => (Finset.mem_image.mp hm).elim fun k _ => k.elim0,
      fun hm => (Finset.notMem_empty _ (SeedAssignment.mem_activeAt_iff.mp hm).1).elim⟩
  have hO0 := outerTop_init_inv c le_rfl le_rfl (by decide : 3 ≤ 12) htmp htf hx_b hcl himg₀
    (fun k => k.elim0)
  let z₀ := ((x.set (tmp ⟨0, by decide⟩) 1).set (tmp ⟨1, by decide⟩) (P.depth + 1)).set
    (tmp ⟨2, by decide⟩) P.depth
  let zSp := z₀.set (tmp ⟨4, by decide⟩) 1
  have hsp0 (a : ℕ) (ha : 3 ≤ a) (hne : a ≠ 4) (ha' : a < 12) : zSp.regs (tmp ⟨a, ha'⟩) = 0 :=
    Eq.trans (set_two_regs_ne _ (tmp_ne htmp a 2 (by omega)) (tmp_ne htmp a 4 hne))
      (Eq.trans (set_two_regs_ne _ (tmp_ne htmp a 0 (by omega)) (tmp_ne htmp a 1 (by omega)))
        (hx0 _ (htf _)))
  obtain ⟨hcut_end, hI0⟩ := outerSpan_init_inv (j := P.depth) (zLv := z₀) (zSp := zSp) c le_rfl
    le_rfl (by decide : 9 ≤ 12) htmp htf (Equiv.refl _) himg₀ hO0 (hO0.bounded.set hfit1) rfl
    ((Function.update_of_ne (htf ⟨4, by decide⟩).symm 1 z₀.regs).trans hO0.frontier_eq)
    (fun _ _ hnt => Function.update_of_ne (hnt ⟨4, by decide⟩).symm 1 z₀.regs)
    (fun k hk => Function.update_of_ne (tmp_ne htmp k 4 (by omega)) 1 z₀.regs)
    (Eq.trans (hsp0 3 le_rfl (by decide) (by decide)) (Nat.zero_mul _).symm)
    ((Function.update_self (tmp ⟨4, by decide⟩) 1 z₀.regs).trans hcnt1.symm)
    ((hsp0 5 (by decide) (by decide) (by decide)).trans (ite_eq_right (Nat.lt_irrefl P.depth)).symm)
  let zR0 := (zSp.set (tmp ⟨6, by decide⟩) 0).set (tmp ⟨8, by decide⟩) 0
  have hr0 : 0 < subtreeCount P c.lvl0 P.depth := lt_of_lt_of_eq Nat.one_pos hcnt1.symm
  have hcur0 := (Nat.add_lt_add_left hr0 _).trans_le (subtreeBase_add_count_le P le_rfl c.u₀)
  let c1 := c.levelCut z₀.mem (Equiv.refl _) le_rfl 1
  have hcut1 : c1 = 0 := Nat.eq_zero_of_le_zero (sliceCut_le_len _ _)
  have hempty (i : Fin (c1 - c.levelCut z₀.mem (Equiv.refl _) le_rfl 0)) : False :=
    Nat.not_lt_zero _ ((Nat.add_lt_of_lt_sub' i.isLt).trans_le hcut1.le)
  have hy := postSample_canonical_props (j := P.depth) (rIdx := 0) (memY := zR0.mem) c le_rfl
    le_rfl le_rfl hr0 (Nat.zero_le _) hI0.bit_frame hI0.seed_ne hI0.rem_tup (fun k => k.elim0)
    (fun i => (hempty i).elim) (fun _ _ _ _ => rfl)
  have hpr_emp : (c.seeds z₀.mem).primSetAt c.S P.depth le_rfl
      ⟨subtreeBase P c.lvl0 c.u₀.val P.depth + 0, hcur0⟩ = ∅ := by
    dsimp only [c, SeedAssignment.primSetAt, SeedAssignment.activeAt]
    rw [Finset.filter_empty, Finset.image_empty]
  have hstep := finishInnerStep_neg (z := zR0) (zCl := zR0) (s₁ := memoryState 0 zR0) c le_rfl
    (Nat.zero_le _) hcur0 (by decide : 10 ≤ 12) htmp htf (fun k => k.elim0) hI0 hy
    (by
      dsimp only
      rw [hpr_emp]
      exact isGoodNodeSeed_leaf_empty rfl _)
    ⟨rfl, wellFormed_memoryState hI0.regs.bounded, hcl, fun i => (hempty i).elim,
      fun _ _ _ _ => rfl⟩ (fun _ _ _ => rfl) hI0.regs
    ((set_two_regs_ne zSp (va := 0) (vb := 0) (by decide : (Fin.succ 9 : Fin 13) ≠ Fin.succ 6)
        (by decide : (Fin.succ 9 : Fin 13) ≠ Fin.succ 8)).trans
      ((hsp0 9 (by decide) (by decide) (by decide)).trans hcut1.symm))
  let yIn := (zR0.set (tmp ⟨8, by decide⟩) c1).set (tmp ⟨6, by decide⟩) 1
  refine ⟨h, x, _, finishOuterStep_inv (j := P.depth) (zLv := z₀) (yIn := yIn) (σ₀ := Equiv.refl _)
    c le_rfl le_rfl (by decide : 9 ≤ 12) htmp htf hO0 (fun k => k.elim0) hcut_end ?_⟩
  rw [hcnt1]
  exact hstep.inv

private theorem exists_state_with_item_tuples {totalBits : ℕ} (buf : ItemBufEnv)
    (hfbw : buf.fieldBits ≤ buf.w) (hst : buf.stride = 6 * buf.fieldBits + 1)
    (ts : ℕ → ItemTuple) (s₀ : Memory.State) (hwf₀ : Memory.WellFormed buf.w s₀)
    (hfr₀ : buf.streamBase + packedWords totalBits 1 buf.w ≤ s₀.frontier) :
    ∀ m : ℕ, buf.itemsBitOff + m * buf.stride ≤ totalBits →
      (∀ i < m, (ts i).ltPow buf.fieldBits) →
      ∃ s : Memory.State, s.frontier = s₀.frontier ∧ Memory.WellFormed buf.w s ∧
        (∀ off width, off + width ≤ buf.itemsBitOff →
          readBitsAt buf.streamBase off width buf.w s.mem =
            readBitsAt buf.streamBase off width buf.w s₀.mem) ∧
        ∀ i < m, readItemTuple buf s.mem i = ts i := by
  intro m
  induction m with
  | zero => exact fun _ _ => ⟨s₀, rfl, hwf₀, fun _ _ _ => rfl, fun _ _ => by omega⟩
  | succ m ih =>
    intro hbd hlt
    obtain ⟨s, hfr, hwf, hpre, hprev⟩ :=
      ih (by stride_omega [Nat.le_succ m]) fun i hi => hlt i (Nat.lt_succ_of_lt hi)
    obtain ⟨-, hfr', hwf', hrd, hbits⟩ := (writeItemTupleGenProg_framedTriple (w := buf.w)
      (e := buf) (idx := m) rfl hfbw hst hbd hwf (hfr₀.trans_eq hfr.symm)
      (hlt m (Nat.lt_succ_self m))).post
    refine ⟨_, hfr'.trans hfr, hwf', fun off k hk => (hbits off k (Or.inl (hk.trans
      (Nat.le_add_right _ _)))).trans (hpre off k hk), fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with him | rfl
    · refine (readItemTuple_congr fun off k _ h2 => hbits off k (Or.inl ?_)).trans (hprev i him)
      dsimp only [itemSlotBitOff, itemDoneBitOff] at h2 ⊢
      stride_omega
    · exact hrd

private theorem witness_good_root_state :
    let L := thresholdLogN 1 1
    let w := 2 * L
    ∃ (h : ValidRegime (2 ^ w) 2 (2 ^ L) (2 ^ L) 1 1 1 1) (s₀ : Memory.State),
      let P := canonicalSchedule h
      let sb := (canonicalTreeLayout h w 0).mm.streamBase
      let S₀ := P.paddedDom P.initPaddedDict
      let gs₀ := extractAllSeeds P 0 sb P.cap w s₀.mem
      (P.nLow 0 ≤ S₀.card ∧ S₀.card ≤ P.nHigh 0) ∧ Memory.WellFormed w s₀ ∧
      sb + packedWords (layoutTotalBits h) 1 w ≤ s₀.frontier ∧
      ∀ (i : ℕ) (hi : i < 1),
        P.IsGoodNodeSeed i
          (gs₀.seed i (hi.le.trans (Nat.one_le_of_lt P.two_le_depth))
            (P.ancestorAt hi.le ⟨0, P.numNodes_pos 1⟩))
          (gs₀.primSetAt S₀ i (hi.le.trans (Nat.one_le_of_lt P.two_le_depth))
            (P.ancestorAt hi.le ⟨0, P.numNodes_pos 1⟩)) := by
  intro L w
  obtain ⟨h, x, -, hx_b, hx_fr, -, -⟩ := witness_clmul_data
  let P := canonicalSchedule h
  let sb := (canonicalTreeLayout h w 0).mm.streamBase
  have hS := And.intro P.matchesExternal_initPaddedDict.card_lo
    P.matchesExternal_initPaddedDict.card_hi
  obtain ⟨hlo0, hhi0⟩ := SeedAssignment.card_primSetAt_bounds_of_ancestorsGood
    (extractAllSeeds P 0 sb P.cap w x.mem) hS (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩
    (fun _ hi => (Nat.not_lt_zero _ hi).elim)
  rw [primSetAt_zero] at hlo0 hhi0
  obtain ⟨g0, hg0⟩ := P.exists_isGoodNodeSeed (canonicalSchedule_concentrationReady h)
    (Nat.zero_le _) _ hlo0 hhi0
  obtain ⟨hcl_w, hdt_w⟩ := Ops.canonical_seed_widths_le_w h (le_refl (2 ^ w))
  have hlaw := sampleNodeSeed_law P (ℓ := 0) (n_clmul := P.cap) (w := w)
    (nodeBitOff := seedNodeBitOff P 0 0 0) (env := ⟨sb, w, 1⟩) (s₀ := memoryState 0 x) rfl rfl
    (fun h0 => (h0 rfl).elim) (fun _ _ => (effChunkBits_le_clmulChunkBits _ _).trans hcl_w)
    (fun hlt hdt => ⟨(hdt_w 0 hlt).2 hdt, (hdt_w 0 hlt).1⟩)
  obtain ⟨⟨b0, s₀⟩, hs₀_mem, hs₀_eq⟩ := (PMF.mem_support_map_iff _ _ _).mp
    (Eq.mpr (congrArg (fun p : PMF (P.NodeSeed 0) => g0 ∈ p.support) hlaw)
      (Cslib.Probability.PMF.mem_support_uniformOfFintype g0))
  obtain ⟨-, -, -, -, -, -, hic, hcp, hpt⟩ := workspace_chain h
  have hfr₀ : sb + packedWords (layoutTotalBits h) 1 w ≤ (memoryState 0 x).frontier :=
    (canonical_streamBase_add_eq (base := 0) h).le.trans_eq ((Nat.zero_add _).trans hx_fr.symm)
  obtain ⟨-, hs₀_fr, hs₀_wf, -, -⟩ := (BitstreamSample.sampleBitsLoop_support (env := ⟨sb, w, 1⟩)
    rfl (P.nodeHashSeedBits 0) (seedNodeBitOff P 0 0 0) (memoryState 0 x)
    (wellFormed_memoryState hx_b) ((seedNodeBitOff_add_le_workSubtreeItemsOffOf P 0 (Nat.zero_le _)
      (P.numNodes_pos 0)).trans (hic.trans (hcp.trans hpt.le))) hfr₀).2 b0 s₀ hs₀_mem
  refine ⟨h, s₀, hS, hs₀_wf, hfr₀.trans_eq hs₀_fr.symm, fun i hi => ?_⟩
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  dsimp only at hs₀_eq ⊢
  rw [Subsingleton.elim (P.ancestorAt hi.le ⟨0, P.numNodes_pos 1⟩) ⟨0, P.numNodes_pos 0⟩,
    primSetAt_zero]
  exact Eq.mpr (congrArg (fun g => P.IsGoodNodeSeed 0 g _) hs₀_eq) hg0

private example :
    let L := thresholdLogN 1 1
    let w := 2 * L
    ∃ (h : ValidRegime (2 ^ w) 2 (2 ^ L) (2 ^ L) 1 1 1 1) (len : ℕ)
      (origKey : Fin len → Fin (canonicalSchedule h).paddedUniv) (s : Memory.State),
      let P := canonicalSchedule h
      let h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
      let c : SubtreeLoopCtx h :=
        ⟨w, 0, 1, len, 0, ⟨0, P.numNodes_pos 1⟩, P.paddedDom P.initPaddedDict,
          origKey, fun _ => (0, 0), ∅⟩
      ∃ hcur : subtreeBase P 1 0 1 + 0 < P.numNodes 1,
        Memory.WellFormed w s ∧ len ≤ workMaxSubtreeItems P ∧
        0 < c.levelCut s.mem (Equiv.refl _) h1d 1 - c.levelCut s.mem (Equiv.refl _) h1d 0 ∧
        SliceItemsProps c h1d 0 hcur (Equiv.refl _) s.mem s.mem := by
  intro L w
  obtain ⟨h, s₀, hS, hs₀_wf, hs₀_fr, hanc₀⟩ := witness_good_root_state
  let P := canonicalSchedule h
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  let gs₀ := extractAllSeeds P 0 (canonicalTreeLayout h w 0).mm.streamBase P.cap w s₀.mem
  let A := gs₀.activeAt (P.paddedDom P.initPaddedDict) 1 h1d ⟨0, P.numNodes_pos 1⟩
  obtain ⟨-, ⟨-, hA_hi⟩, -⟩ := gs₀.ancestorsGood_invariants hS 1 h1d ⟨0, P.numNodes_pos 1⟩ hanc₀
  have hA_max : A.card ≤ workMaxSubtreeItems P := hA_hi.trans (nHigh_le_workMax P le_rfl h1d)
  let iso := A.orderIsoOfFin rfl
  let ok : Fin A.card → Fin P.paddedUniv := fun k => (iso k).val
  let ts : ℕ → ItemTuple := fun i => if hi : i < A.card then
    ⟨primXL (gs₀.primCoordAt 1 h1d (ok ⟨i, hi⟩)).2,
      primXR (gs₀.primCoordAt 1 h1d (ok ⟨i, hi⟩)).2, 0, 0, 0, 0⟩ else ⟨0, 0, 0, 0, 0, 0⟩
  obtain ⟨-, -, haw, hwa, hat, hti, -, hcp, hpt⟩ := workspace_chain h
  obtain ⟨s₁, -, hs₁_wf, hpre, hrd⟩ := exists_state_with_item_tuples (canonicalItemBuf h w 0)
    (canonical_descFieldBits_bounds h (le_refl (2 ^ w))).2 rfl ts s₀ hs₀_wf hs₀_fr A.card
    ((workSubtreeItemsOffOf_add_mul_le_workBucketCntOffOf P hA_max).trans (hcp.trans hpt.le))
    fun i hi => by
      dsimp only [ts, canonicalItemBuf]
      rw [dite_eq_left hi]
      exact ⟨(primXL_lt le_rfl _).trans_le (Nat.pow_le_pow_right Nat.two_pos
          (canonical_idBits_le_descFieldBits h le_rfl h1d).2),
        ((canonical_quot_and_xR_bounds h (le_refl (2 ^ w)) le_rfl h1d).2 ⟨_, primXR_lt le_rfl _⟩).1,
        Nat.two_pow_pos _, Nat.two_pow_pos _, Nat.two_pow_pos _, Nat.two_pow_pos _⟩
  let c : SubtreeLoopCtx h := ⟨w, 0, 1, A.card, 0, ⟨0, P.numNodes_pos 1⟩,
    P.paddedDom P.initPaddedDict, ok, fun _ => (0, 0), ∅⟩
  have hseeds : c.seeds s₁.mem = gs₀ := extractAllSeeds_congr_nonseed h (le_refl (2 ^ w))
    fun pos _ hhi => hpre pos 1 ((hhi.trans_eq (ite_eq_left rfl)).trans_le
      (haw.trans (hwa.trans (hat.trans hti))))
  have hn0 (k : Fin A.card) : (gs₀.nodeAt 1 h1d (ok k)).val = 0 :=
    congrArg Fin.val (SeedAssignment.mem_activeAt_iff.mp (iso k).property).2
  have hn1 (k : Fin A.card) :=
    (congrArg (fun g => (g.nodeAt 1 h1d (ok k)).val) hseeds).trans (hn0 k)
  have himg₀ : Finset.univ.image ok = A := Finset.ext fun y => ⟨fun hm =>
    (Finset.mem_image.mp hm).elim fun k ⟨_, hk⟩ => Eq.mp (congrArg (· ∈ A) hk) (iso k).property,
    fun hy => Finset.mem_image.mpr ⟨iso.symm ⟨y, hy⟩, Finset.mem_univ _,
      congrArg Subtype.val (iso.apply_symm_apply ⟨y, hy⟩)⟩⟩
  have hprops := sliceItems_canonical_props (j := 1) (rIdx := 0) (σ₀ := Equiv.refl _)
    (mem₀ := s₀.mem) (memLv := s₁.mem) (memZ := s₁.mem) c le_rfl le_rfl le_rfl h1d
    (Nat.two_pow_pos (cumBranchFrom P 1 1)) hS (fun _ _ he => iso.injective (Subtype.ext he))
    himg₀ hanc₀ (fun i hi v => congrArg (fun g => g.seed i (hi.le.trans h1d) v) hseeds)
    (fun _ _ hlt _ ⟨hle, _⟩ => (Nat.not_lt_of_ge hle hlt).elim)
    (fun k₁ k₂ _ => le_of_eq ((hn1 k₁).trans (hn1 k₂).symm))
    (fun k => primTupAt_congr ((hrd k.val k.isLt).trans (dite_eq_left k.isLt))
      (congrArg (fun g => g.primCoordAt 1 h1d (ok k)) hseeds) (fun h' => (Nat.lt_irrefl 1 h').elim)
      ⟨rfl, rfl, fun hlt => (Nat.lt_irrefl 1 hlt).elim, (hn0 k).symm, rfl⟩) (fun _ _ => rfl)
  exact ⟨h, A.card, ok, s₁, lt_of_eq_of_lt (Nat.zero_mul (subtreeCount P 1 1)) (P.numNodes_pos 1),
    hs₁_wf, hA_max, lt_of_lt_of_le Nat.one_pos ((P.nLow_pos h1d).trans hprops.nLow_le), hprops⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

end
