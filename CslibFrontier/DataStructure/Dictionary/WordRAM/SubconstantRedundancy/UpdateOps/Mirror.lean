/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.NodeQuery
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.UpdateOps.Frame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.LoopGeom
import CslibFrontier.Tactic.StrideOmega

/-!
# Mirroring Inner-Node SWAR Metadata into Level-3 DFS Subtree Slices

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Sections 5.3, 5.4, and 5.6). Implements `mirrorSub3InnerMetaGenProg`, which copies an inner node
`(ℓ, u)`'s `tableCap * (idBits + 4)`-bit SWAR metadata word from its primary `metaBaseOff` slot
into its mirrored slot `sub3InnerMetaOff` inside the level-3 DFS subtree region `sub3BaseOff` when
`3 ≤ ℓ`, and returns `()` immediately when `ℓ < 3`.

Both framed specifications have cost `≤ 54` (`48` for `readLevelDescGenProg`, `2` for
`readBitsAtGenProg`, and `4` for `writeBitsAtGenProg`), confine writes to the pre-forest bitstream
word slice `[tl.mm.streamBase, tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w)`, and require
only `U ≤ 2 ^ w` (no `V ≤ 2 ^ w` bound and no extra lower bound on `w`). The raw specification
`mirrorSub3InnerMeta_raw_spec` requires neither `TreeMemRep` nor `ClmulTabRep`, only row `ℓ` of the
canonical `LevelDesc` table when `3 ≤ ℓ`, and `mirrorSub3InnerMeta_canonical_spec` lifts it to
`TreeMemRep` for `st.updateInner ℓ h2 hlt u nd'` after a single-node inner metadata/payload update.

## Main definitions

* `UpdateOps.MirrorSub3Args`, `UpdateOps.encMirrorSub3Args`: `35`-word argument record
  `(env, level, node)` and its faithful register encoding.
* `UpdateOps.sub3InnerMetaOff`: canonical bit offset of inner node `(ℓ, u)`'s mirrored SWAR
  metadata word inside `sub3BaseOffOf P`, built on `Ops.sub3NodeOff`.
* `UpdateOps.mirrorSub3InnerMetaGenProg`, `UpdateOps.MirrorSub3InnerMetaPre`: parameter-free
  metadata-mirroring `Memory.Prog` and its safety domain (enforcing `2 ≤ level < env.ls.depth`).
* `UpdateOps.MirrorSub3RawPost`: postcondition of `mirrorSub3InnerMeta_raw_spec` bundling frontier
  equality, word well-formedness, destination bounds, exact metadata-word copy for `3 ≤ ℓ`, and
  disjoint-slice bitstream preservation.

## Main results

* `UpdateOps.realizes_mirrorSub3InnerMetaGen`: uniform parameter-free `Realizes .exact` certificate
  (`work = 0`) for `mirrorSub3InnerMetaGenProg`.
* `UpdateOps.canonical_sub3_width_bounds`: canonical word-width bounds
  `sub3TotalBits P (leafSubBitsOf P) ≤ w` and `P.idBits 3 + 4 ≤ w` for `3 ≤ depth` and
  `U ≤ 2 ^ w`.
* `UpdateOps.sub3_node_bounds`: width and `[sub3BaseOffOf P, leafSub2BaseOffOf P)` containment
  bounds for any mirrored `sub3` node entry at level `3 ≤ ℓ ≤ depth`.
* `UpdateOps.mirrorSub3InnerMeta_raw_spec`: `MirrorSub3InnerMetaPre` and cost-`54`
  `Memory.FramedTriple` specification over a canonical layout without `TreeMemRep` or
  `ClmulTabRep`.
* `UpdateOps.mirrorSub3InnerMeta_canonical_spec`: `MirrorSub3InnerMetaPre` and cost-`54`
  `Memory.FramedTriple` specification establishing `UpdateOps.PreWorkUpdatePost` for
  `st.updateInner ℓ h2 hlt u nd'` (restoring `TreeMemRep` and preserving `rootForestPot` and slices
  at or above `workTmpHdrOffOf`).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.UpdateOps

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.SubconstantRedundancy.TreeSchedule.TreeState (nodeWait_inner)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsProbe
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageTable
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

/-! ## Section 1: Argument Record, Program, and Realization -/

/-- `35`-word argument record `(env, level, node)` for `mirrorSub3InnerMetaGenProg`. -/
structure MirrorSub3Args where
  /-- Compact non-root node environment (`33` words). -/
  env : NodeSubEnv
  /-- Target inner tree level `ℓ` (`2 ≤ ℓ < depth`). -/
  level : ℕ
  /-- Node index `u` at level `ℓ`. -/
  node : ℕ
  deriving DecidableEq

/-- Faithful `35`-word register encoding of `MirrorSub3Args`. -/
word_enc_structure encMirrorSub3Args : MirrorSub3Args where
  env : encNodeSubEnv, level : wordWords, node : wordWords

instance : WordEncoding MirrorSub3Args := ⟨35, encMirrorSub3Args⟩

/-- Canonical bit offset of inner node `(ℓ, u)`'s mirrored SWAR metadata word inside the level-3
DFS subtree region (`sub3NodeOff` plus `P.nodeHashSeedBits ℓ`). -/
@[expose] def sub3InnerMetaOff (P : TreeSchedule) (ℓ u : ℕ) : ℕ :=
  let cb := cumBranchFrom P 3 ℓ
  sub3NodeOff P (u / 2 ^ cb) ℓ (u % 2 ^ cb) + P.nodeHashSeedBits ℓ

/-- Copy inner node `(a.level, a.node)`'s `tableCap * (idBits + 4)`-bit SWAR metadata word from its
primary `metaBaseOff` slot into its mirrored slot inside `sub3BaseOff` when `3 ≤ a.level`, and
return `()` immediately when `a.level < 3` (`35`-word input, `cost ≤ 54`). -/
def mirrorSub3InnerMetaGenProg (a : MirrorSub3Args) : Memory.Prog Unit :=
  if a.level < 3 then
    pure ()
  else do
    let dℓ ← readLevelDescGenProg
      ⟨a.env.ip.streamBase, a.env.ip.descBaseOff, a.env.ip.descFieldBits, a.env.ip.w, a.level⟩
    let mBits := dℓ.tableCap * (dℓ.idBits + 4)
    let srcOff := dℓ.metaBaseOff + a.node * mBits
    let metaWord ← readBitsAtGenProg ⟨a.env.ip.streamBase, srcOff, mBits, a.env.ip.w⟩
    let cb3 := dℓ.cumBranchBits - a.env.ls.cumBranchBits3
    let u3 := a.node >>> cb3
    let vRel := a.node &&& ((1 <<< cb3) - 1)
    let dstOff := a.env.ls.sub3BaseOff + u3 * a.env.ls.sub3TotalBits + dℓ.sub3RelOff +
      vRel * (dℓ.nodeHashSeedBits + mBits) + dℓ.nodeHashSeedBits
    writeBitsAtGenProg (⟨a.env.ip.streamBase, dstOff, mBits, a.env.ip.w⟩, metaWord)

/-- Safety domain for `mirrorSub3InnerMetaGenProg`, enforcing `2 ≤ w`,
`2 ≤ a.level < a.env.ls.depth`, and (when `3 ≤ a.level`) descriptor/bitstream access and exact
word-fit bounds for the decoded row `dℓ`. -/
structure MirrorSub3InnerMetaPre (w : ℕ) (a : MirrorSub3Args) (s : Memory.State) : Prop where
  /-- Word width holds the branch threshold constant `3` (`3 < 2 ^ w`). -/
  two_le_w : 2 ≤ w
  /-- Target level is a non-root level (`2 ≤ a.level`). -/
  two_le_level : 2 ≤ a.level
  /-- Target level is strictly below the leaf level (`a.level < a.env.ls.depth`). -/
  level_lt_depth : a.level < a.env.ls.depth
  /-- Active-branch (`3 ≤ a.level`) descriptor read, arithmetic fit, shift/mask, and
  source/destination `BitAccessPre` obligations. -/
  active : 3 ≤ a.level →
    let loc : LevelDescLoc :=
      ⟨a.env.ip.streamBase, a.env.ip.descBaseOff, a.env.ip.descFieldBits, a.env.ip.w, a.level⟩
    let dℓ := readLevelDescPure loc s.mem
    let mBits := dℓ.tableCap * (dℓ.idBits + 4)
    let cb3 := dℓ.cumBranchBits - a.env.ls.cumBranchBits3
    let srcOff := dℓ.metaBaseOff + a.node * mBits
    let dstOff := a.env.ls.sub3BaseOff + (a.node >>> cb3) * a.env.ls.sub3TotalBits +
      dℓ.sub3RelOff + (a.node &&& (2 ^ cb3 - 1)) * (dℓ.nodeHashSeedBits + mBits) +
      dℓ.nodeHashSeedBits
    LevelDescAccessPre w loc s ∧
    Fits w (dℓ.idBits + 4) ∧
    Fits w (dℓ.nodeHashSeedBits + mBits) ∧
    a.env.ls.cumBranchBits3 ≤ dℓ.cumBranchBits ∧
    cb3 < w ∧
    Fits w srcOff ∧
    Fits w dstOff ∧
    BitAccessPre w ⟨a.env.ip.streamBase, srcOff, mBits, a.env.ip.w⟩ s ∧
    BitAccessPre w ⟨a.env.ip.streamBase, dstOff, mBits, a.env.ip.w⟩ s

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for
`mirrorSub3InnerMetaGenProg`. -/
theorem realizes_mirrorSub3InnerMetaGen :
    Realizes .exact mirrorSub3InnerMetaGenProg WordEncoding.encode WordEncoding.encode
      MirrorSub3InnerMetaPre (fun _ _ => 0) := by
  realize [realizes_readLevelDescGen, realizes_readBitsAtGen, realizes_writeBitsAtGen]
  all_goals
    obtain ⟨hw2, _, _, hact⟩ := h
    have h3_lt : 3 < 2 ^ w :=
      lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos hw2)
    first
    | (dsimp only [Fits] at *
       omega)
    | (obtain ⟨hrd_p, hib_f, hsn_f, hcb_le, hcb_w, hsrc_f, hdst_f, hr_p, hw_p⟩ :=
         hact (by omega)
       obtain ⟨hrd_st, _, hrd_res⟩ := readLevelDesc_state_and_cost
         ⟨d.env.ip.streamBase, d.env.ip.descBaseOff, d.env.ip.descFieldBits,
           d.env.ip.w, d.level⟩ s
       try rw [clientState_readBitsAtGenProg]
       try rw [hrd_st]
       try rw [hrd_res]
       try rw [Nat.one_shiftLeft]
       first
       | exact hrd_p
       | exact hr_p
       | exact hw_p
       | (have hpow_pos : 1 ≤ 2 ^ ((readLevelDescPure
             ⟨d.env.ip.streamBase, d.env.ip.descBaseOff, d.env.ip.descFieldBits,
               d.env.ip.w, d.level⟩ s.mem).cumBranchBits -
             d.env.ls.cumBranchBits3) := Nat.one_le_two_pow
          have hpow_lt := Nat.pow_lt_pow_right Nat.one_lt_two hcb_w
          dsimp only [Fits] at *
          omega))

/-! ## Section 2: Level-3 Mirror Geometry and Raw Framed Specification -/

/-- Canonical word-width bounds for level-3 DFS subtree mirroring: whenever `U ≤ 2 ^ w` and
`3 ≤ depth`, both `sub3TotalBits P (leafSubBitsOf P)` and `P.idBits 3 + 4` fit within `w` bits. -/
theorem canonical_sub3_width_bounds {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    (h3 : 3 ≤ (canonicalSchedule h).depth) :
    let P := canonicalSchedule h
    sub3TotalBits P (leafSubBitsOf P) ≤ w ∧ P.idBits 3 + 4 ≤ w := by
  intro P
  have hn2 := h.two_le_n
  have h2n := h.two_mul_n_le_univ
  have hL_w : Nat.log 2 n ≤ w := (Nat.log_lt_of_lt_pow (by omega) (by omega)).le
  have hL300 : 300 ≤ Nat.log 2 n := h.three_hundred_le_log_log.trans (Nat.log_le_self 2 _)
  have hs3 := canonical_sub3TotalBits_add_idBits3_le h h3
  dsimp only [P]
  omega

/-- For any node `(ℓ, u)` at level `3 ≤ ℓ ≤ P.depth`, its `sub3` node-entry width fits within
`sub3TotalBits P (leafSubBitsOf P)` and its mirrored slice `sub3NodeOff` lies inside
`[sub3BaseOffOf P, leafSub2BaseOffOf P)`. -/
theorem sub3_node_bounds (P : TreeSchedule) {ℓ : ℕ}
    (h3 : 3 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) :
    let cb := cumBranchFrom P 3 ℓ
    let off := sub3NodeOff P (u.val / 2 ^ cb) ℓ (u.val % 2 ^ cb)
    sub3NodeBits P (leafSubBitsOf P) ℓ ≤ sub3TotalBits P (leafSubBitsOf P) ∧
    sub3BaseOffOf P ≤ off ∧
    off + sub3NodeBits P (leafSubBitsOf P) ℓ ≤ leafSub2BaseOffOf P := by
  intro cb off
  have hdiv : u.val / 2 ^ cb < P.numNodes 3 :=
    Nat.div_lt_of_lt_mul (n := 2 ^ cb) (lt_of_lt_of_eq u.isLt
      ((numNodes_eq_mul_two_pow_cumBranchFrom P h3).trans (Nat.mul_comm _ _)))
  have hrel := sub3RelOff_add_node_le_total P (leafSubBitsOf P) h3 hℓ
    (Nat.mod_lt u.val (Nat.two_pow_pos cb))
  have hsl := sub3_slice_end_le P (h3.trans hℓ) ⟨u.val / 2 ^ cb, hdiv⟩
  dsimp only [off, sub3NodeOff, cb] at hrel hsl ⊢
  omega

private theorem sub3_inner_geom (P : TreeSchedule) {ℓ : ℕ}
    (h3 : 3 ≤ ℓ) (hlt : ℓ < P.depth) (u : Fin (P.numNodes ℓ)) :
    let cb := cumBranchFrom P 3 ℓ
    sub3NodeBits P (leafSubBitsOf P) ℓ = P.nodeHashSeedBits ℓ + nodeInnerMetaBits P ℓ ∧
    sub3NodeBits P (leafSubBitsOf P) ℓ ≤ sub3TotalBits P (leafSubBitsOf P) ∧
    sub3BaseOffOf P ≤ sub3InnerMetaOff P ℓ u.val ∧
    sub3InnerMetaOff P ℓ u.val + nodeInnerMetaBits P ℓ =
      sub3NodeOff P (u.val / 2 ^ cb) ℓ (u.val % 2 ^ cb) +
        sub3NodeBits P (leafSubBitsOf P) ℓ ∧
    sub3InnerMetaOff P ℓ u.val + nodeInnerMetaBits P ℓ ≤ leafSub2BaseOffOf P := by
  intro cb
  have hsn : sub3NodeBits P (leafSubBitsOf P) ℓ =
      P.nodeHashSeedBits ℓ + nodeInnerMetaBits P ℓ :=
    congrArg (P.nodeHashSeedBits ℓ + ·) (ite_eq_left hlt)
  obtain ⟨hsn_tot, hlo, hhi⟩ := sub3_node_bounds P h3 hlt.le u
  dsimp only [sub3InnerMetaOff, cb]
  omega

private structure Sub3NodeInDisj (P : TreeSchedule) (ℓ u j off wd : ℕ) : Prop where
  bits_le : sub3NodeBits P (leafSubBitsOf P) j ≤ sub3TotalBits P (leafSubBitsOf P)
  lo : sub3BaseOffOf P ≤ off
  hi : off + wd ≤ leafSub2BaseOffOf P
  disj : 3 ≤ ℓ → off + wd ≤ sub3InnerMetaOff P ℓ u ∨
    sub3InnerMetaOff P ℓ u + nodeInnerMetaBits P ℓ ≤ off

private theorem sub3_node_in_and_disj (P : TreeSchedule) {ℓ j v_rel off wd : ℕ}
    (hlt : ℓ < P.depth) (u : Fin (P.numNodes ℓ))
    (u₃ : Fin (P.numNodes 3))
    (h3j : 3 ≤ j) (hjd : j ≤ P.depth) (hv : v_rel < 2 ^ cumBranchFrom P 3 j)
    (hlo : sub3NodeOff P u₃.val j v_rel ≤ off)
    (hhi : off + wd ≤ sub3NodeOff P u₃.val j v_rel + sub3NodeBits P (leafSubBitsOf P) j)
    (hsame : u₃.val = u.val / 2 ^ cumBranchFrom P 3 ℓ → j = ℓ →
      v_rel = u.val % 2 ^ cumBranchFrom P 3 ℓ →
      off + wd ≤ sub3NodeOff P u₃.val j v_rel + P.nodeHashSeedBits j) :
    Sub3NodeInDisj P ℓ u.val j off wd := by
  have hj_rel := sub3RelOff_add_node_le_total P (leafSubBitsOf P) h3j hjd hv
  have hsl := sub3_slice_end_le P (h3j.trans hjd) u₃
  have hlo0 : sub3BaseOffOf P ≤ off :=
    ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))).trans hlo
  have hhi0 : off + wd ≤ leafSub2BaseOffOf P := by
    dsimp only [sub3NodeOff] at hhi
    omega
  refine ⟨(Nat.le_add_left _ _).trans hj_rel, hlo0, hhi0, fun h3ℓ => ?_⟩
  let cb := cumBranchFrom P 3 ℓ
  obtain ⟨_, _, _, hdst_end, _⟩ := sub3_inner_geom P h3ℓ hlt u
  have hu_mod := Nat.mod_lt u.val (Nat.two_pow_pos cb)
  have hdst_lo : sub3NodeOff P (u.val / 2 ^ cb) ℓ (u.val % 2 ^ cb) ≤
      sub3InnerMetaOff P ℓ u.val := Nat.le_add_right _ _
  rcases eq_or_ne u₃.val (u.val / 2 ^ cb) with hu3 | hu3
  · by_cases hje : j = ℓ ∧ v_rel = u.val % 2 ^ cb
    · obtain ⟨rfl, rfl⟩ := hje
      exact Or.inl ((hsame hu3 rfl rfl).trans_eq
        (congrArg (fun q => sub3NodeOff P q j (u.val % 2 ^ cb) + P.nodeHashSeedBits j) hu3))
    · let b := sub3BaseOffOf P + u.val / 2 ^ cb * sub3TotalBits P (leafSubBitsOf P)
      have hstep {a c r : ℕ} (h3a : 3 ≤ a) (hac : a < c) (hr : r < 2 ^ cumBranchFrom P 3 a) :
          b + sub3RelOff P (leafSubBitsOf P) a + r * sub3NodeBits P (leafSubBitsOf P) a +
            sub3NodeBits P (leafSubBitsOf P) a ≤ b + sub3RelOff P (leafSubBitsOf P) c := by
        have hsum := (Finset.sum_Ico_succ_top h3a (fun m => (P.numNodes m / P.numNodes 3) *
          sub3NodeBits P (leafSubBitsOf P) m)).symm.le.trans
          (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right hac))
        rw [numNodes_div_eq_two_pow_cumBranchFrom P h3a] at hsum
        dsimp only [sub3RelOff]
        stride_omega
      rw [hu3] at hlo hhi
      exact (level_slot_disj (baseOf := fun m => b + sub3RelOff P (leafSubBitsOf P) m)
        (strideOf := sub3NodeBits P (leafSubBitsOf P)) (j := j) (ℓ := ℓ)
        (v := v_rel) (u := u.val % 2 ^ cb)
        (fun hjl => hstep h3j hjl hv) (fun hℓj => hstep h3ℓ hℓj hu_mod)
        (fun hj hv' => hje ⟨hj, hv'⟩) hlo hhi).imp
        (fun h1 => h1.trans hdst_lo) (fun h2 => hdst_end.le.trans h2)
  · have hu_rel := sub3RelOff_add_node_le_total P (leafSubBitsOf P) h3ℓ hlt.le hu_mod
    dsimp only [sub3NodeOff, cb] at hlo hhi hdst_lo hdst_end hj_rel hu_rel hu3
    rcases lt_or_gt_of_ne hu3 with hlt3 | hgt3
    · exact Or.inl (by stride_omega)
    · exact Or.inr (by stride_omega)

private abbrev mirrorDstOf (ls : LeafStageEnv) (u : ℕ) (dℓ : LevelDesc) : ℕ :=
  let mBits := dℓ.tableCap * (dℓ.idBits + 4)
  let cb3 := dℓ.cumBranchBits - ls.cumBranchBits3
  ls.sub3BaseOff + (u / 2 ^ cb3) * ls.sub3TotalBits + dℓ.sub3RelOff +
    (u % 2 ^ cb3) * (dℓ.nodeHashSeedBits + mBits) + dℓ.nodeHashSeedBits

private theorem mirrorDstOf_canonical {U V n R p_min q_min p_max q_max w base ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h3 : 3 ≤ ℓ) (hlt : ℓ < (canonicalSchedule h).depth) (u : ℕ) :
    let P := canonicalSchedule h
    mirrorDstOf (nodeSubEnvOf (canonicalTreeLayout h w base)).ls u
      (mkCanonicalLevelDesc P (canonicalLayoutOffsets P) P.cap ℓ) =
      sub3InnerMetaOff P ℓ u := by
  have h1 : 1 ≤ ℓ := by omega
  dsimp only [mirrorDstOf, nodeSubEnvOf, TreeLayout.leafStageEnv, canonicalTreeLayout,
    mkCanonicalDfsEnv, mkCanonicalLevelDesc, canonicalLayoutOffsets, sub3InnerMetaOff,
    sub3NodeOff, sub3NodeBits, cumBranchFrom]
  simp only [ite_eq_left h1, ite_eq_left h3, ite_eq_left hlt]

private theorem mirrorSub3_exec_ge3 {w totalBits : ℕ} {a : MirrorSub3Args}
    {dℓ : LevelDesc} {s : Memory.State}
    (h3 : 3 ≤ a.level) (hw_eq : a.env.ip.w = w) (hfb_pos : 0 < a.env.ip.descFieldBits)
    (hbd : a.env.ip.descBaseOff + (a.level + 1) * (24 * a.env.ip.descFieldBits) ≤ totalBits)
    (hw_pos : 0 < w) (hwf : Memory.WellFormed w s)
    (hfr : a.env.ip.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (hdesc : readLevelDescPure
      ⟨a.env.ip.streamBase, a.env.ip.descBaseOff, a.env.ip.descFieldBits, w, a.level⟩
      s.mem = dℓ)
    (hm_w : dℓ.tableCap * (dℓ.idBits + 4) ≤ w)
    (hsrc : dℓ.metaBaseOff + a.node * (dℓ.tableCap * (dℓ.idBits + 4)) < totalBits)
    (hdst :
      let mBits := dℓ.tableCap * (dℓ.idBits + 4)
      let cb3 := dℓ.cumBranchBits - a.env.ls.cumBranchBits3
      a.env.ls.sub3BaseOff + (a.node / 2 ^ cb3) * a.env.ls.sub3TotalBits + dℓ.sub3RelOff +
        (a.node % 2 ^ cb3) * (dℓ.nodeHashSeedBits + mBits) + dℓ.nodeHashSeedBits < totalBits) :
    let sb := a.env.ip.streamBase
    let mBits := dℓ.tableCap * (dℓ.idBits + 4)
    let cb3 := dℓ.cumBranchBits - a.env.ls.cumBranchBits3
    let srcOff := dℓ.metaBaseOff + a.node * mBits
    let dstOff := a.env.ls.sub3BaseOff + (a.node / 2 ^ cb3) * a.env.ls.sub3TotalBits +
      dℓ.sub3RelOff + (a.node % 2 ^ cb3) * (dℓ.nodeHashSeedBits + mBits) + dℓ.nodeHashSeedBits
    Memory.FramedTriple w s (mirrorSub3InnerMetaGenProg a) 54
      (Set.Ico sb (sb + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      readBitsAt sb dstOff mBits w t.mem = readBitsAt sb srcOff mBits w s.mem ∧
      ∀ off width, (off + width ≤ dstOff ∨ dstOff + mBits ≤ off) →
        readBitsAt sb off width w t.mem = readBitsAt sb off width w s.mem := by
  intro sb mBits cb3 srcOff dstOff
  dsimp only [mirrorSub3InnerMetaGenProg]
  rw [ite_eq_right (Nat.not_lt.mpr h3), hw_eq]
  refine (readLevelDesc_framedTriple
    (loc := ⟨a.env.ip.streamBase, a.env.ip.descBaseOff, a.env.ip.descFieldBits, w, a.level⟩)
    rfl hfb_pos hbd hw_pos hfr).call_eq (c₂ := 6) (Set.empty_subset _) ?_
  rw [hdesc]
  dsimp only
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 4) hw_pos sb srcOff mBits hsrc hfr ?_
  rw [Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  refine (writeBitsAtGenProg_framedTriple (a := ⟨sb, dstOff, mBits, w⟩)
    rfl hm_w hdst hwf hfr).mono le_rfl fun _ t ht => ?_
  subst ht
  exact ⟨rfl, hwf.writeBitsAt hm_w _,
    readBitsAt_writeBitsAt_self _ _ _ _ _ (readBitsAt_lt _ _ _ _ _),
    fun _ _ hd => readBitsAt_writeBitsAt_of_disjoint hw_pos hd.symm _ _⟩

/-- Postcondition of `mirrorSub3InnerMeta_raw_spec` after running `mirrorSub3InnerMetaGenProg` on
canonical inner node `(ℓ, u)` from state `s`. -/
structure MirrorSub3RawPost {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base ℓ u : ℕ)
    (s t : Memory.State) : Prop where
  /-- Memory frontier is unchanged from `s`. -/
  frontier_eq : t.frontier = s.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w t
  /-- When `3 ≤ ℓ`, the mirrored metadata slice lies inside
  `[sub3BaseOffOf P, leafSub2BaseOffOf P)`. -/
  dst_bounds : 3 ≤ ℓ →
    let P := canonicalSchedule h
    sub3BaseOffOf P ≤ sub3InnerMetaOff P ℓ u ∧
      sub3InnerMetaOff P ℓ u + nodeInnerMetaBits P ℓ ≤ leafSub2BaseOffOf P
  /-- When `3 ≤ ℓ`, the mirrored `nodeInnerMetaBits P ℓ`-bit slice in `t.mem` equals the primary
  inner-node metadata word read from `s.mem`. -/
  copied : 3 ≤ ℓ →
    let P := canonicalSchedule h
    let sb := (canonicalTreeLayout h w base).mm.streamBase
    let ie := nodeInnerTableEnv h w sb ℓ u
    readBitsAt sb (sub3InnerMetaOff P ℓ u) (nodeInnerMetaBits P ℓ) w t.mem =
      readBitsAt sb ie.metaBitOff (innerMetaBits ie) w s.mem
  /-- Every bitstream slice is unchanged from `s.mem` when `ℓ < 3`, or when it is disjoint from
  `[sub3InnerMetaOff P ℓ u, sub3InnerMetaOff P ℓ u + nodeInnerMetaBits P ℓ)`. -/
  outside_eq : ∀ off width,
    let P := canonicalSchedule h
    (ℓ < 3 ∨ off + width ≤ sub3InnerMetaOff P ℓ u ∨
      sub3InnerMetaOff P ℓ u + nodeInnerMetaBits P ℓ ≤ off) →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w t.mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w s.mem

/-- Raw canonical specification for `mirrorSub3InnerMetaGenProg` on inner node `(ℓ, u)`
(`2 ≤ ℓ < depth`), without `TreeMemRep` or `ClmulTabRep`: given `U ≤ 2 ^ w`, the pre-forest
bitstream frontier bound, `Memory.WellFormed w s`, and canonical `LevelDesc` row `ℓ` whenever
`3 ≤ ℓ`, establishes `MirrorSub3InnerMetaPre` and a cost-`54` `Memory.FramedTriple` confined to
`[tl.mm.streamBase, tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w)`. -/
theorem mirrorSub3InnerMeta_raw_spec
    {U V n R p_min q_min p_max q_max w base ℓ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (h2 : 2 ≤ ℓ) (hlt : ℓ < (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ))
    (hdesc : 3 ≤ ℓ →
      readLevelDescPure
        ⟨(canonicalTreeLayout h w base).mm.streamBase,
          (canonicalTreeLayout h w base).dfs.descBaseOff,
          (canonicalTreeLayout h w base).dfs.descFieldBits, w, ℓ⟩ s.mem =
        mkCanonicalLevelDesc (canonicalSchedule h)
          (canonicalLayoutOffsets (canonicalSchedule h)) (canonicalSchedule h).cap ℓ) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : MirrorSub3Args := ⟨nodeSubEnvOf tl, ℓ, u.val⟩
    MirrorSub3InnerMetaPre w arg s ∧
    Memory.FramedTriple w s (mirrorSub3InnerMetaGenProg arg) 54
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      fun _ t => MirrorSub3RawPost h w base ℓ u.val s t := by
  intro P tl arg
  have hn2 := h.two_le_n
  have h2n := h.two_mul_n_le_univ
  have hw2 : 2 ≤ w := (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp (by omega : 2 ^ 2 ≤ 2 ^ w)
  by_cases hlt3 : ℓ < 3
  · have hno {α : Prop} (h3 : 3 ≤ ℓ) : α := absurd h3 (Nat.not_le.mpr hlt3)
    refine ⟨⟨hw2, h2, hlt, hno⟩, ?_⟩
    rw [mirrorSub3InnerMetaGenProg, ite_eq_left (show arg.level < 3 from hlt3)]
    exact Memory.FramedTriple.pure ⟨rfl, hwf, hno, hno, fun _ _ _ => rfl⟩
  · have h3 : 3 ≤ ℓ := Nat.le_of_not_lt hlt3
    have h1 : 1 ≤ ℓ := Nat.one_le_of_lt h2
    obtain ⟨_, aw, wm, ms, s2, l2, lw, wf, _, _, _⟩ := canonical_region_order h
    have hl2_fbo := (l2.trans (lw.le.trans (Nat.le_add_right _ _))).trans_lt wf
    obtain ⟨_, _, hfbo_U⟩ := forestBitOff_slack_and_lt h
    have hfit_fbo : Fits w (forestBitOffOf P) := hfbo_U.trans_le hU
    obtain ⟨hfb_pos, hfb_w⟩ := canonical_descFieldBits_bounds h hU
    obtain ⟨ds, sa, _, _⟩ := seedRegion_le_waitRegion P
    have hdesc_bd := (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right hlt.le 1))
      _).trans (ds.trans (sa.trans (aw.trans (wm.trans (ms.trans (s2.trans hl2_fbo.le))))))
    obtain ⟨htot_w, hid3_w⟩ := canonical_sub3_width_bounds h hU (h3.trans hlt.le)
    obtain ⟨hsn, hsn_tot, hdst_lo, _, hdst_hi⟩ := sub3_inner_geom P h3 hlt u
    have hsn_w := hsn.symm.le.trans (hsn_tot.trans htot_w)
    have hm_w := (Nat.le_add_left _ _).trans hsn_w
    have hid_w := (Nat.add_le_add_right (idBits_anti_of_le P (by decide) h3 hlt.le) 4).trans hid3_w
    have hsrc_lt := ((Nat.le_add_right _ _).trans
      ((innerMeta_bounds h w tl.mm.streamBase h2 hlt u).2.trans s2)).trans_lt hl2_fbo
    have hdst_lt := ((Nat.le_add_right _ _).trans hdst_hi).trans_lt hl2_fbo
    have hcb_w : P.cumBranchBits ℓ - P.cumBranchBits 3 < w := (Nat.sub_le _ _).trans_lt
      ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
        (((P.numNodes_le_cap hlt.le).trans_eq (canonicalSchedule_cap h)).trans_lt (by omega)))
    let dℓ := mkCanonicalLevelDesc P (canonicalLayoutOffsets P) P.cap ℓ
    have hid_eq : dℓ.idBits = P.idBits ℓ := ite_eq_left h1
    have hm_eq : dℓ.tableCap * (dℓ.idBits + 4) = nodeInnerMetaBits P ℓ :=
      congrArg₂ (fun c i => c * (i + 4)) (ite_eq_left h1 : dℓ.tableCap = P.tableCap ℓ) hid_eq
    have hsrc_eq : dℓ.metaBaseOff + arg.node * (dℓ.tableCap * (dℓ.idBits + 4)) =
        metaBaseOffOf P ℓ + u.val * nodeInnerMetaBits P ℓ :=
      congrArg (metaBaseOffOf P ℓ + u.val * ·) hm_eq
    have hdst_eq : mirrorDstOf arg.env.ls arg.node dℓ = sub3InnerMetaOff P ℓ u.val :=
      mirrorDstOf_canonical h h3 hlt u.val
    dsimp only [mirrorDstOf] at hdst_eq
    have hd : readLevelDescPure ⟨arg.env.ip.streamBase, arg.env.ip.descBaseOff,
        arg.env.ip.descFieldBits, arg.env.ip.w, arg.level⟩ s.mem = dℓ := hdesc h3
    refine ⟨⟨hw2, h2, hlt, fun _ => ?_⟩, ?_⟩
    · dsimp only
      rw [hd, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, hdst_eq, hsrc_eq, hm_eq,
        hid_eq]
      exact ⟨⟨forestBitOffOf P, rfl, hfb_pos, hfb_w, hdesc_bd, hdesc_bd.trans_lt hfit_fbo, hfr⟩,
        hid_w.trans_lt Nat.lt_two_pow_self, hsn_w.trans_lt Nat.lt_two_pow_self,
        P.cumBranchBits_mono h3, hcb_w, hsrc_lt.trans hfit_fbo, hdst_lt.trans hfit_fbo,
        ⟨forestBitOffOf P, rfl, by omega, hm_w, hsrc_lt, hfr⟩,
        ⟨forestBitOffOf P, rfl, by omega, hm_w, hdst_lt, hfr⟩⟩
    · refine (mirrorSub3_exec_ge3 (w := w) (a := arg) (dℓ := dℓ) h3 rfl hfb_pos hdesc_bd
        (by omega : 0 < w) hwf hfr (hdesc h3) (hm_eq.le.trans hm_w) (hsrc_eq.le.trans_lt hsrc_lt)
        (hdst_eq.le.trans_lt hdst_lt)).mono le_rfl fun _ t ⟨hfr', hwf', hcp, hout⟩ => ?_
      rw [hdst_eq, hsrc_eq, hm_eq] at hcp
      rw [hdst_eq, hm_eq] at hout
      exact ⟨hfr', hwf', fun _ => ⟨hdst_lo, hdst_hi⟩, fun _ => hcp,
        fun o wd hd' => hout o wd (hd'.resolve_left hlt3)⟩

/-! ## Section 3: Canonical `TreeMemRep` Specification -/

private theorem ne_val_of_dep_ne {f : ℕ → ℕ} {j ℓ : ℕ} {v : Fin (f j)} {u : Fin (f ℓ)}
    (hne : ∀ heq : j = ℓ, heq ▸ v ≠ u) (heq : j = ℓ) : v.val ≠ u.val := by
  subst heq
  exact Fin.val_ne_of_ne (hne rfl)

private theorem sub3Matches_updateInner {U V n R p_min q_min p_max q_max w base padCard ℓ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {mem₀ mem₁ mem₂ : ℕ → ℕ}
    (hU : U ≤ 2 ^ w) (hrep0 : TreeMemRep h w base scheme st padCard mem₀)
    (h2 : 2 ≤ ℓ) (hlt : ℓ < (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ)) (nd' : (canonicalSchedule h).InnerNode ℓ)
    (hseeds : (st.updateInner ℓ h2 hlt u nd').seeds = st.seeds)
    (hmeta_self : InnerTableMetaRep
      (nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase ℓ u.val)
      nd'.table.tableMeta mem₁)
    (hcopied : 3 ≤ ℓ →
      let P := canonicalSchedule h
      let sb := (canonicalTreeLayout h w base).mm.streamBase
      let ie := nodeInnerTableEnv h w sb ℓ u.val
      readBitsAt sb (sub3InnerMetaOff P ℓ u.val) (nodeInnerMetaBits P ℓ) w mem₂ =
        readBitsAt sb ie.metaBitOff (innerMetaBits ie) w mem₁)
    (hsub_r : ∀ off wd,
      let P := canonicalSchedule h
      sub3BaseOffOf P ≤ off → off + wd ≤ leafSub2BaseOffOf P →
      (3 ≤ ℓ → off + wd ≤ sub3InnerMetaOff P ℓ u.val ∨
        sub3InnerMetaOff P ℓ u.val + nodeInnerMetaBits P ℓ ≤ off) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem₂ =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem₀)
    (h3 : 3 ≤ (canonicalSchedule h).depth) (u₃ : Fin ((canonicalSchedule h).numNodes 3)) :
    Sub3SubtreeMatches (canonicalSchedule h) (canonicalSchedule h).cap w
      (canonicalTreeLayout h w base).mm.streamBase (leafSubBitsOf (canonicalSchedule h))
      (st.updateInner ℓ h2 hlt u nd') u₃
      (readBitsAt (canonicalTreeLayout h w base).mm.streamBase
        ((canonicalTreeLayout h w base).dfs.sub3BaseOff +
          u₃.val * (canonicalTreeLayout h w base).dfs.sub3TotalBits)
        (sub3TotalBits (canonicalSchedule h) (leafSubBitsOf (canonicalSchedule h))) w mem₂) := by
  let P := canonicalSchedule h
  let bOff := sub3BaseOffOf P + u₃.val * sub3TotalBits P (leafSubBitsOf P)
  have hlen := (canonical_sub3_width_bounds h hU h3).1
  refine sub3SubtreeMatches_of_slice (P := canonicalSchedule h) (leafSubBits := leafSubBitsOf P)
    (baseOff := bOff) hlen fun j h3j hjd v_rel hv_rel => ?_
  intro u_j nOff
  obtain ⟨hs0, hm0⟩ := (hrep0.sub3Matches h3 u₃).2 bOff mem₀ rfl j h3j hjd v_rel hv_rel
  have hread {o wd} hlo hhi hs :=
    let g := sub3_node_in_and_disj P hlt u u₃ h3j hjd hv_rel (off := o) (wd := wd) hlo hhi hs
    And.intro g.bits_le (hsub_r o wd g.lo g.hi g.disj)
  have hns : P.nodeHashSeedBits j ≤ sub3NodeBits P (leafSubBitsOf P) j := Nat.le_add_right _ _
  have g0 := hread (o := nOff) le_rfl (Nat.add_le_add_left hns nOff) fun _ _ _ => le_rfl
  refine ⟨(congrArg (fun g => g.seed j hjd u_j) hseeds).trans (hs0.trans (by
      simpa only [Nat.add_zero] using (extractNodeSeed_congr_of_slice (relOff := 0)
        (hns.trans (g0.1.trans hlen)) (Nat.zero_add _).le g0.2).symm)), ?_⟩
  have htail {x} (hx : x = if j < (canonicalSchedule h).depth then P.tableCap j * (P.idBits j + 4)
      else leafSubBitsOf P) : nOff + P.nodeHashSeedBits j + x ≤ nOff + sub3NodeBits P _ j :=
    ((Nat.add_assoc _ _ _).trans (congrArg (fun y => nOff + (P.nodeHashSeedBits j + y)) hx)).le
  have huj : u_j.val = v_rel + 2 ^ cumBranchFrom P 3 j * u₃.val := (Nat.add_comm _ _).trans
    (congrArg (v_rel + ·) ((Nat.shiftLeft_eq _ _).trans (Nat.mul_comm _ _)))
  split_ifs at hm0 ⊢ with hj_lt
  · by_cases hsame : ∃ heq : j = ℓ, heq ▸ u_j = u
    · obtain ⟨rfl, hu_eq⟩ := hsame
      rw [show u_j = u from hu_eq, st.inner_updateInner_self]
      obtain ⟨hq, hr⟩ := (Nat.div_mod_unique (Nat.two_pow_pos _)).mpr
        ⟨huj.symm.trans (congrArg Fin.val hu_eq), hv_rel⟩
      let sb := (canonicalTreeLayout h w base).mm.streamBase
      exact hmeta_self.congr (e₀ := nodeInnerTableEnv h w sb j u.val) (e₁ := ⟨w, sb,
        nOff + P.nodeHashSeedBits j, 0, P.tableCap j, P.idBits j, 0, 0⟩) le_rfl rfl rfl
        ((congrArg (fun o => readBitsAt sb (o + P.nodeHashSeedBits j) (nodeInnerMetaBits P j) w
          mem₂) (congrArg₂ (sub3NodeOff P · j ·) hq.symm hr.symm)).trans (hcopied h3j))
    · have hne := not_exists.mp hsame
      rw [st.inner_updateInner_of_ne h2 hlt u nd' (by omega) hj_lt u_j hne]
      exact hm0.congr le_rfl rfl rfl (hread (Nat.le_add_right _ _) (htail (ite_eq_left hj_lt).symm)
        fun hq hj hr => False.elim (ne_val_of_dep_ne hne hj (huj.trans ((congrArg (fun k =>
          v_rel + 2 ^ cumBranchFrom P 3 k * u₃.val) hj).trans
          ((Nat.div_mod_unique (Nat.two_pow_pos _)).mp ⟨hq.symm, hr.symm⟩).1)))).2
  · exact (hread (Nat.le_add_right _ _) (htail (ite_eq_right hj_lt).symm)
      fun _ hj _ => absurd (hj ▸ hlt) hj_lt).2.trans hm0

private theorem innerMeta_end_le {P : TreeSchedule} {ℓ N : ℕ}
    (h2 : 2 ≤ ℓ) (hlt : ℓ < P.depth) (hℓN : ℓ < N) (u : Fin (P.numNodes ℓ)) :
    metaBaseOffOf P ℓ + u.val * nodeInnerMetaBits P ℓ + nodeInnerMetaBits P ℓ ≤
      metaBaseOffOf P N :=
  level_slot_end_le (levelInnerMetaSliceBits P) hℓN u.isLt (ite_eq_left ⟨h2, hlt⟩)

private abbrev innerPayBase {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (m : ℕ) : ℕ :=
  let P := canonicalSchedule h
  payloadBaseOffOf h + cumPayloadQuotBitsOf P m + cumPayloadSlotsOf P m * Nat.clog 2 P.valBound

private abbrev innerPayStride (P : TreeSchedule) (m : ℕ) : ℕ :=
  P.tableCap m * (Nat.clog 2 (P.quotUniv m) + Nat.clog 2 P.valBound)

/-- Canonical specification for `mirrorSub3InnerMetaGenProg ⟨nodeSubEnvOf tl, ℓ, u.val⟩` after a
single-node update to inner node `(ℓ, u)` (`2 ≤ ℓ < depth`) confined to its primary metadata and
payload slices, where `nd'` preserves `seed` and `wait` and `ClmulTabRep` holds on `s₁.mem`:
establishes `MirrorSub3InnerMetaPre` and a cost-`54` `Memory.FramedTriple` confined to
`[tl.mm.streamBase, tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w)`. -/
theorem mirrorSub3InnerMeta_canonical_spec
    {U V n R p_min q_min p_max q_max w base padCard ℓ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {mem₀ : ℕ → ℕ} {s₁ : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr1 : base + totalSpaceWords h w ≤ s₁.frontier)
    (hwf1 : Memory.WellFormed w s₁)
    (hrep0 : TreeMemRep h w base scheme st padCard mem₀)
    (hclmul1 : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w s₁.mem)
    (h2 : 2 ≤ ℓ) (hlt : ℓ < (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ))
    (nd' : (canonicalSchedule h).InnerNode ℓ)
    (hseed_nd : nd'.seed = (st.inner ℓ h2 hlt u).seed)
    (hwait_nd : nd'.wait = (st.inner ℓ h2 hlt u).wait)
    (hinner_self : InnerTableRep
      (nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase ℓ u.val)
      ((canonicalSchedule h).quotUniv ℓ) (canonicalSchedule h).valBound nd'.table s₁.mem)
    (hframe1 : ∀ off width,
      (off + width ≤
          (nodeInnerTableEnv h w
            (canonicalTreeLayout h w base).mm.streamBase ℓ u.val).metaBitOff ∨
        (nodeInnerTableEnv h w
            (canonicalTreeLayout h w base).mm.streamBase ℓ u.val).metaBitOff +
          innerMetaBits
            (nodeInnerTableEnv h w
              (canonicalTreeLayout h w base).mm.streamBase ℓ u.val) ≤ off) →
      (off + width ≤
          (nodeInnerTableEnv h w
            (canonicalTreeLayout h w base).mm.streamBase ℓ u.val).payloadBitOff ∨
        (nodeInnerTableEnv h w
            (canonicalTreeLayout h w base).mm.streamBase ℓ u.val).payloadBitOff +
          innerPayloadBits
            (nodeInnerTableEnv h w
              (canonicalTreeLayout h w base).mm.streamBase ℓ u.val) ≤ off) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w s₁.mem =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₀) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : MirrorSub3Args := ⟨nodeSubEnvOf tl, ℓ, u.val⟩
    MirrorSub3InnerMetaPre w arg s₁ ∧
    Memory.FramedTriple w s₁ (mirrorSub3InnerMetaGenProg arg) 54
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      fun _ t => PreWorkUpdatePost h w base padCard scheme
        (st.updateInner ℓ h2 hlt u nd') mem₀ s₁ t := by
  obtain ⟨_, aw, wm, ms, s2, l2, lw, wf, fp, ps, _⟩ := canonical_region_order h
  obtain ⟨d, sa, _, _⟩ := seedRegion_le_waitRegion (canonicalSchedule h)
  let sb := (canonicalTreeLayout h w base).mm.streamBase
  obtain ⟨hm_lo, hm_hi⟩ := innerMeta_bounds h w sb h2 hlt u
  obtain ⟨hp_lo, hp_hi⟩ := innerPayload_bounds_canonical h w sb ℓ h2 hlt u
  dsimp only [sb] at hm_lo hm_hi hp_lo hp_hi
  have hd1 := (hrep0.descRep.congr fun _ _ hb => hframe1 _ _
    (Or.inl (hb.trans (d.trans (by omega)))) (Or.inl (hb.trans (d.trans (by omega))))) ℓ hlt.le
  have hrdy := canonical_seedEvalReady_forest h hU hfr1 hclmul1
  obtain ⟨hpre, hft⟩ := mirrorSub3InnerMeta_raw_spec hU hrdy.hfr_st hwf1 h2 hlt u fun _ => hd1
  refine ⟨hpre, hft.weaken subset_rfl fun _ t hp hmod => ?_⟩
  have hd2 {o wd} hd := hp.outside_eq o wd ((lt_or_ge ℓ 3).imp id hd)
  have h2r {o wd} (hs : o + wd ≤ sub3BaseOffOf _ ∨ leafSub2BaseOffOf _ ≤ o) :=
    hd2 fun h3 => hs.imp (fun hx => hx.trans (hp.dst_bounds h3).1) (le_trans (hp.dst_bounds h3).2)
  have h0 {o wd} hs hm hq := (h2r (o := o) (wd := wd) hs).trans (hframe1 o wd hm hq)
  have hseeds := st.seeds_updateInner_of_seed_eq h2 hlt u nd' hseed_nd
  have hrt := root_and_pot_congr hrep0.rootRep fun _ _ _ _ => h0 (by omega) (by omega) (by omega)
  refine ⟨hp.frontier_eq, hp.wf, treeMemRep_of_preserved_prefix hU hrep0 hseeds rfl
    (hclmul1.congr (Nat.zero_lt_of_lt hrdy.h2bTri_lt) fun a _ ha2 =>
      hmod.2 a (ha2.trans_le hrdy.hfr_cl) fun hs => Nat.not_le.mpr ha2 hs.1)
    (fun _ _ _ => h0 (by omega) (by omega) (by omega))
    (sub3Matches_updateInner hU hrep0 h2 hlt u nd' hseeds hinner_self.metaRep hp.copied
      fun _ _ _ _ hd => (hd2 hd).trans (hframe1 _ _ (by omega) (by omega)))
    hrt.1 (fun j h2j hltj v => ?_) (waitRep_congr_all hrep0 (fun j h2j hj v => ?_)
      fun _ _ _ _ => h0 (by omega) (by omega) (by omega)) (fun v => ?_),
    hrt.2, fun _ _ _ => h2r (by omega)⟩
  · by_cases hs : ∃ heq : j = ℓ, heq ▸ v = u
    · obtain ⟨rfl, rfl⟩ := hs
      rw [st.inner_updateInner_self]
      exact hinner_self.congr (h2r (Or.inl hm_hi)) fun _ _ _ _ => h2r (by omega)
    · have hne := not_exists.mp hs
      rw [st.inner_updateInner_of_ne h2 hlt u nd' h2j hltj v hne]
      have hjm := (innerMeta_bounds h w sb h2j hltj v).2
      refine (hrep0.innerRep j h2j hltj v).congr (h0 (Or.inl hjm)
        (level_slot_disj (baseOf := metaBaseOffOf _) (strideOf := nodeInnerMetaBits _)
          (fun hjl => innerMeta_end_le h2j hltj hjl v) (fun hℓj => innerMeta_end_le h2 hlt hℓj u)
          (ne_val_of_dep_ne hne) le_rfl le_rfl) (Or.inl (hjm.trans (by omega)))) fun _ _ ha hb => ?_
      have hpa := (innerPayload_bounds_canonical h w sb j h2j hltj v).1.trans ha
      exact h0 (by omega) (by omega)
        (level_slot_disj (baseOf := innerPayBase h) (strideOf := innerPayStride _)
          (fun hjl => innerPayload_end_le h w sb h2j hltj hjl v)
          (fun hℓj => innerPayload_end_le h w sb h2 hlt hℓj u) (ne_val_of_dep_ne hne) ha hb)
  · by_cases hs : ∃ heq : j = ℓ, heq ▸ v = u
    · obtain ⟨rfl, rfl⟩ := hs
      simp only [nodeWait_inner _ h2 hlt, st.inner_updateInner_self, hwait_nd]
    · exact st.nodeWait_updateInner_other h2 hlt u nd' h2j hj v (not_exists.mp hs)
  · obtain ⟨hs_lo, hs_hi, hsp_hi⟩ := leaf_hdr_bounds (w := w) (base := base) h v
    refine splitLeaf_congr (hrep0.leavesRep v) ((hd2 fun h3ℓ => ?_).trans
      (hframe1 _ _ (Or.inr (hm_hi.trans hs_lo)) (Or.inl (hs_hi.trans (by omega)))))
      (h0 (Or.inr (l2.trans (Nat.le_add_right _ _)))
        (Or.inr (le_trans (by omega) (Nat.le_add_right (leafSpillHdrBaseOffOf _) _)))
        (Or.inl (hsp_hi.trans (by omega)))) fun _ _ ha _ => ?_
    · obtain ⟨hveq, hvsn, hdiv⟩ := leafSub_eq_ge3 (w := w) (base := base) h (h3ℓ.trans hlt.le) v
      exact (sub3_node_in_and_disj _ hlt u ⟨_, hdiv⟩ (h3ℓ.trans hlt.le) le_rfl
        (Nat.mod_lt _ (Nat.two_pow_pos _)) ((Nat.le_add_right _ _).trans_eq hveq.symm)
        (((Nat.add_le_add_right hveq.le _).trans_eq (Nat.add_assoc _ _ _)).trans
          (Nat.add_le_add_left hvsn.symm.le _)) fun _ _ _ => by omega).disj h3ℓ
    · have ha' := (Nat.le_add_right (leafSlotsBaseOffOf h) _).trans ha
      exact h0 (by omega) (by omega) (by omega)

/-! ## Section 4: Non-Vacuity Checks -/

/-- Unconditional concrete `w = 16` witness (at `Memory.Prog` level, not a compiled native run)
exercising `MirrorSub3InnerMetaPre` on `ℓ = 2` and `ℓ = 4` (`depth = 5`, `u = 3`, `cb3 = 1`,
`u3 = 1`, `vRel = 1`), copying the `5`-bit word `21` across 16-bit word boundaries from bit `1935`
to bit `2030` while leaving bit `1935` and the adjacent `2`-bit seed prefix at bit `2028` intact,
alongside `realizes_mirrorSub3InnerMetaGen`. -/
private example :
    let ls : LeafStageEnv := ⟨⟨16, 0, 1, 1, 1, 1, 1, 0, 0⟩, 5, 0, 0, 2000, 20, 0, 1, 0, 0, 0, 0, 0,
      0⟩
    let env : NodeSubEnv := ⟨ls, ⟨16, 1, 0, 0, 0⟩, ⟨0, 16, 0, 16, 0, 0⟩⟩
    Realizes .exact mirrorSub3InnerMetaGenProg WordEncoding.encode WordEncoding.encode
      MirrorSub3InnerMetaPre (fun _ _ => 0) ∧
    ∃ s₁ : Memory.State,
      readBitsAt 0 2030 5 16 s₁.mem = 0 ∧
      MirrorSub3InnerMetaPre 16 ⟨env, 2, 0⟩ s₁ ∧
      MirrorSub3InnerMetaPre 16 ⟨env, 4, 3⟩ s₁ ∧
      Memory.FramedTriple 16 s₁ (mirrorSub3InnerMetaGenProg ⟨env, 4, 3⟩) 54
        (Set.Ico 0 (0 + packedWords 2100 1 16)) fun _ t =>
        t.frontier = 200 ∧ Memory.WellFormed 16 t ∧
        readBitsAt 0 2030 5 16 t.mem = 21 ∧
        readBitsAt 0 1935 5 16 t.mem = 21 ∧
        readBitsAt 0 2028 2 16 t.mem = 0 := by
  intro ls env
  let d4 : LevelDesc :=
    ⟨2, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1920, 0, 0, 1⟩
  let s₀ : Memory.State := ⟨writeBitsAt 0 1935 5 16 (fun _ => 0) 21, 200⟩
  have hwf₀ : Memory.WellFormed 16 s₀ :=
    (⟨by decide, fun _ => Nat.two_pow_pos 16⟩ : Memory.WellFormed 16 ⟨fun _ => 0, 200⟩).writeBitsAt
      (by decide) 21
  have ⟨s₁, hfr₁, hwf₁, hd₁, hdisj₁⟩ : ∃ s₁ : Memory.State,
      s₁.frontier = 200 ∧ Memory.WellFormed 16 s₁ ∧
      readLevelDescPure ⟨0, 0, 16, 16, 4⟩ s₁.mem = d4 ∧
      ∀ off width, (off + width ≤ 0 + 4 * (24 * 16) ∨ 0 + (4 + 1) * (24 * 16) ≤ off) →
        readBitsAt 0 off width 16 s₁.mem = readBitsAt 0 off width 16 s₀.mem := by
    have hd4_lt : d4.FieldsLt 16 := by
      dsimp only [LevelDesc.FieldsLt, d4]
      decide
    obtain ⟨_, _, _, hp⟩ := framedTriple_iff_realization.mp
      (writeLevelDesc_framedTriple (w := 16) (totalBits := 2100) (loc := ⟨0, 0, 16, 16, 4⟩)
        (desc := d4) (s₀ := s₀) rfl (by decide) (by decide) hd4_lt (by decide) hwf₀
        (by decide))
    exact ⟨_, hp⟩
  have hfr : 0 + packedWords 2100 1 16 ≤ s₁.frontier :=
    (by decide : 0 + packedWords 2100 1 16 ≤ 200).trans_eq hfr₁.symm
  have hsrc₁ : readBitsAt 0 1935 5 16 s₁.mem = 21 :=
    (hdisj₁ 1935 5 (Or.inr (by decide))).trans
      (readBitsAt_writeBitsAt_self _ _ _ _ _ (by decide))
  have hzero (o wd : ℕ) (ho : 1940 ≤ o) : readBitsAt 0 o wd 16 s₁.mem = 0 :=
    (hdisj₁ o wd (Or.inr (by omega))).trans
      ((readBitsAt_writeBitsAt_of_disjoint (bitPos := 1935) (k := 5) (w := 16) (by decide)
        (Or.inl ho) _ _).trans (readBitSlice_zero rfl rfl))
  refine ⟨realizes_mirrorSub3InnerMetaGen, s₁, hzero 2030 5 (by decide),
    ⟨by decide, by decide, by decide, fun h => absurd h (by decide)⟩,
    ⟨by decide, by decide, by decide, fun _ => ?_⟩, ?_⟩
  · dsimp only [env, ls]
    rw [hd₁]
    exact ⟨⟨2100, rfl, by decide, by decide, by decide, by decide, hfr⟩,
      by decide, by decide, by decide, by decide, by decide, by decide,
      ⟨2100, rfl, by decide, by decide, by decide, hfr⟩,
      ⟨2100, rfl, by decide, by decide, by decide, hfr⟩⟩
  · refine (mirrorSub3_exec_ge3 (a := ⟨env, 4, 3⟩) (dℓ := d4) (totalBits := 2100)
      (by decide) rfl (by decide) (by decide) (by decide) hwf₁ hfr hd₁
      (by decide) (by decide) (by decide)).mono le_rfl fun _ t ⟨hfr', hwf', hcp, hout⟩ => ?_
    dsimp only [env, ls, d4] at hcp
    exact ⟨hfr'.trans hfr₁, hwf', hcp.trans hsrc₁,
      (hout 1935 5 (Or.inl (by decide))).trans hsrc₁,
      (hout 2028 2 (Or.inl (by decide))).trans (hzero 2028 2 (by decide))⟩

/-- Closed `ValidRegime` witness at `U = 2 ^ w` with `3 < (canonicalSchedule h).depth` (via
`Ops.exists_validRegime_four_le_depth`), unconditionally instantiating
`mirrorSub3InnerMeta_raw_spec` at both `ℓ = 2` (no-op) and `ℓ = 3` (active mirror branch, after
writing canonical descriptor row `3`), and instantiating `mirrorSub3InnerMeta_canonical_spec` at
`ℓ = 3` as an identity update conditionally on `TreeMemRep` (whose initialization is deferred under
`#5349`). -/
private example :
    ∃ (U V n R w : ℕ) (h : ValidRegime U V n R 1 1 1 1)
      (h3 : 3 < (canonicalSchedule h).depth) (s₁ : Memory.State),
      U ≤ 2 ^ w ∧
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      let S := Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w)
      (MirrorSub3InnerMetaPre w ⟨nodeSubEnvOf tl, 2, 0⟩ s₁ ∧
        Memory.FramedTriple w s₁ (mirrorSub3InnerMetaGenProg ⟨nodeSubEnvOf tl, 2, 0⟩) 54 S
          fun _ t => MirrorSub3RawPost h w 0 2 0 s₁ t) ∧
      (MirrorSub3InnerMetaPre w ⟨nodeSubEnvOf tl, 3, 0⟩ s₁ ∧
        Memory.FramedTriple w s₁ (mirrorSub3InnerMetaGenProg ⟨nodeSubEnvOf tl, 3, 0⟩) 54 S
          fun _ t => MirrorSub3RawPost h w 0 3 0 s₁ t) ∧
      (∀ scheme st padCard (s : Memory.State),
        0 + totalSpaceWords h w ≤ s.frontier → Memory.WellFormed w s →
        TreeMemRep h w 0 scheme st padCard s.mem →
        let u₃ : Fin (P.numNodes 3) := ⟨0, P.numNodes_pos 3⟩
        MirrorSub3InnerMetaPre w ⟨nodeSubEnvOf tl, 3, 0⟩ s ∧
        Memory.FramedTriple w s (mirrorSub3InnerMetaGenProg ⟨nodeSubEnvOf tl, 3, 0⟩) 54 S
          fun _ t => PreWorkUpdatePost h w 0 padCard scheme
            (st.updateInner 3 (by decide) h3 u₃ (st.inner 3 (by decide) h3 u₃)) s.mem s t) := by
  obtain ⟨L, hreg, hL1, h4⟩ := exists_validRegime_four_le_depth
  have h3 : 3 < (canonicalSchedule hreg).depth := h4
  let P := canonicalSchedule hreg
  let tl := canonicalTreeLayout hreg (2 * L) 0
  have hV : 2 ≤ 2 ^ (2 * L) :=
    (pow_one 2).symm.le.trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
  obtain ⟨_, _, hsp_lt⟩ := fits_layoutTotalBits_and_space hreg le_rfl hV
  have hfr0 : tl.mm.streamBase + packedWords (forestBitOffOf P) 1 (2 * L) ≤
      totalSpaceWords hreg (2 * L) :=
    (Nat.add_le_add_left (packedWords_mono (forestBitOff_lt_layoutTotalBits hreg).le le_rfl)
      tl.mm.streamBase).trans_eq
      ((canonical_streamBase_add_eq (w := 2 * L) (base := 0) hreg).trans (Nat.zero_add _))
  obtain ⟨hfb_pos, hfb_w⟩ := canonical_descFieldBits_bounds hreg le_rfl
  obtain ⟨_, aw, wm, ms, s2, l2, lw, wf, _, _, _⟩ := canonical_region_order hreg
  obtain ⟨ds, sa, _, _⟩ := seedRegion_le_waitRegion P
  have hbd3 := (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right h3.le 1))
    _).trans (ds.trans (sa.trans (aw.trans (wm.trans (ms.trans (s2.trans
      (l2.trans (lw.le.trans ((Nat.le_add_right _ _).trans wf.le)))))))))
  have ⟨s₁, hfr₁, hwf₁, hd₁⟩ : ∃ s₁ : Memory.State,
      s₁.frontier = totalSpaceWords hreg (2 * L) ∧ Memory.WellFormed (2 * L) s₁ ∧
      readLevelDescPure ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits, 2 * L, 3⟩
        s₁.mem = mkCanonicalLevelDesc P (canonicalLayoutOffsets P) P.cap 3 := by
    obtain ⟨_, _, _, ha, hb, hc, _⟩ := framedTriple_iff_realization.mp
      (writeLevelDesc_framedTriple (totalBits := forestBitOffOf P)
        (loc := ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits, 2 * L, 3⟩)
        (s₀ := ⟨fun _ => 0, totalSpaceWords hreg (2 * L)⟩) rfl hfb_pos hfb_w
        (canonical_levelDescFieldsLt hreg h3.le) hbd3
        ⟨hsp_lt.trans (validRegime_eight_mul_n_mul_w_lt_two_pow hreg le_rfl),
          fun _ => Nat.two_pow_pos _⟩ hfr0)
    exact ⟨_, ha, hb, hc⟩
  have hfr₁' := hfr0.trans_eq hfr₁.symm
  exact ⟨2 ^ (2 * L), 2, 2 ^ L, 2 ^ L, 2 * L, hreg, h3, s₁, le_rfl,
    mirrorSub3InnerMeta_raw_spec le_rfl hfr₁' hwf₁ le_rfl (by omega) ⟨0, P.numNodes_pos 2⟩
      (fun h => absurd h (by decide)),
    mirrorSub3InnerMeta_raw_spec le_rfl hfr₁' hwf₁ (by decide) h3 ⟨0, P.numNodes_pos 3⟩
      (fun _ => hd₁),
    fun _ st _ _ hfr hwf hrep => mirrorSub3InnerMeta_canonical_spec le_rfl hfr hwf hrep
      hrep.clmulRep (by decide) h3 ⟨0, P.numNodes_pos 3⟩
      (st.inner 3 (by decide) h3 ⟨0, P.numNodes_pos 3⟩) rfl rfl
      (hrep.innerRep 3 (by decide) h3 ⟨0, P.numNodes_pos 3⟩) (fun _ _ _ _ => rfl)⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.UpdateOps

end
