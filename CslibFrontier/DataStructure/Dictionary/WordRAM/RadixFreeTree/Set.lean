/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.WordRAM.RadixFreeTree.Layout
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.StrideOmega

/-!
# Point-Update (`freeTreeSetGenProg`) for Height-5 `B`-ary `RadixFreeTree`

This module implements and verifies the deterministic `O(nodeChunks)` bottom-up point-update
routine `freeTreeSetGenProg` for height-`5` `B`-ary free-slot radix trees over
`Cslib.DataStructure.Dictionary.WordRAM.RadixFreeTree.Layout` and
`BitPackedArray.writeBitSliceGenProg`.

## Main definitions

* `freeTreeSetAtGenProg`, `freeTreeSetGenProg`: deterministic `O(nodeChunks)` point-update
  programs flipping leaf slot `slot < p.B ^ 6` and updating summary bits along the root path.

## Main results

* `realizesBounded_freeTreeSetAt`, `realizesBounded_freeTreeSetGen`: `RealizesBounded .exact`
  (`¬ReadsWidth`) certificates.
* `framedTriple_freeTreeSetGen`, `freeTreeSetGenProg_spec`: `Memory.FramedTriple` and pure
  functional correctness specifications against `FreeSlotTree.setSlot`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.RadixFreeTree

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.FourRussians

/-- Recursive height-`h` `freeTreeSet` program setting slot `slot` to `occBit` (`0` = free). -/
def freeTreeSetAtGenProg : (h : ℕ) → FreeTreeParams × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | 0, (p, (nodeIdx, (slot, occBit))) =>
    if nodeIdx ≤ p.maxNodeIdx ∧ slot < p.B then do
      let bitIdx ← pure (nodeIdx * p.B + slot)
      writeBitSliceGenProg
        (((p.frp.base + p.offTree, (bitIdx / p.frp.w, bitIdx % p.frp.w)), (1, p.frp.w)),
          occBit &&& 1)
    else pure ()
  | h + 1, (p, (nodeIdx, (slot, occBit))) => do
    let powH ← powLitProg (h + 1) p.B
    let childOff := slot / powH
    let childSlot := slot % powH
    let childNode := nodeIdx * p.B + childOff
    if nodeIdx ≤ p.maxNodeIdx ∧ childOff < p.B ∧ childNode ≤ p.maxNodeIdx then do
      freeTreeSetAtGenProg h (p, (childNode, (childSlot, occBit)))
      let fz ← nodeFirstZeroProg ((p, h), childNode)
      let sumBit := if fz = p.B then 1 else 0
      let bitIdx ← pure (nodeIdx * p.B + childOff)
      writeBitSliceGenProg
        (((p.frp.base + p.offTree + (h + 1) * p.regWords,
          (bitIdx / p.frp.w, bitIdx % p.frp.w)), (1, p.frp.w)), sumBit)
    else pure ()

/-- Deterministic `O(nodeChunks)` Word-RAM subroutine setting slot `slot < p.B ^ 6` of tree
`treeIdx` to occupancy bit `occBit` (`0` = free, `1` = occupied). -/
def freeTreeSetGenProg : FreeTreeParams × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit :=
  freeTreeSetAtGenProg 5

private theorem memBit_writeBitSlice_self {base w idx val : ℕ} (hw : 0 < w)
    (hval : val < 2) (mem : ℕ → ℕ) :
    memBit base w (writeBitSlice base (idx / w) (idx % w) 1 w mem val) idx =
      decide (val = 1) := by
  have h := congrArg (·.testBit 0)
    (readBitSlice_writeBitSlice_self base (idx / w) (idx % w) 1 w mem hval)
  rw [testBit_readBitSlice (Nat.mod_lt _ hw) hw _ Nat.one_pos, Nat.add_zero,
    Nat.mul_comm _ w, Nat.div_add_mod] at h
  rw [memBit, h]
  rcases (by omega : val = 0 ∨ val = 1) with rfl | rfl <;> decide

private theorem memBit_writeBitSlice_ne {base w idx idx' val : ℕ} (hw : 0 < w) (hne : idx' ≠ idx)
    (mem : ℕ → ℕ) :
    memBit base w (writeBitSlice base (idx / w) (idx % w) 1 w mem val) idx' =
      memBit base w mem idx' := by
  have h := congrArg (·.testBit 0)
    (readBitSlice_writeBitSlice_of_disjoint (base := base)
      (wOff := idx / w) (bOff := idx % w) (k := 1)
      (wOff' := idx' / w) (bOff' := idx' % w) (k' := 1) (w := w)
      (Nat.mod_lt idx hw) (Nat.mod_lt idx' hw)
      (by stride_omega [Nat.mul_comm (idx / w) w, Nat.mul_comm (idx' / w) w]) mem val)
  simpa only [memBit, testBit_readBitSlice (Nat.mod_lt idx' hw) hw _ Nat.one_pos,
    Nat.add_zero, Nat.mul_comm _ w, Nat.div_add_mod] using h

private theorem writeBitSlice_subset_level {p : FreeTreeParams} {frontier lvl nodeIdx off : ℕ}
    (hv : p.Valid frontier)
    (hbd : (nodeIdx + 1) * p.B ≤ (p.maxNodeIdx + 1) * p.B) (hoff : off < p.B) :
    let regBase := p.frp.base + p.offTree + lvl * p.regWords
    Set.Ico (regBase + (nodeIdx * p.B + off) / p.frp.w)
      (regBase + (nodeIdx * p.B + off) / p.frp.w + 2) ⊆ p.levelRegion lvl := by
  intro regBase addr ha
  have := (Nat.add_le_add_right (Nat.div_le_div_right (node_bit_lt_total hbd hoff).le) 2).trans
    hv.regWords_ge
  have := Nat.zero_le ((nodeIdx * p.B + off) / p.frp.w)
  simp only [FreeTreeParams.levelRegion, Set.mem_Ico, regBase] at ha ⊢
  stride_omega

private theorem firstZeroNodePure_eq_B_iff_hasFree_false {p : FreeTreeParams} {h nodeIdx : ℕ}
    {mem : ℕ → ℕ} :
    (firstZeroNodePure p h nodeIdx p.B mem = p.B) ↔
      (extractFreeTreeAt p mem h nodeIdx).hasFree = false := by
  rw [firstZeroNodePure_eq_head?, show (extractFreeTreeAt p mem h nodeIdx).hasFree =
      (List.ofFn fun i : Fin p.B =>
        !memBit (p.frp.base + p.offTree + h * p.regWords) p.frp.w mem
          (nodeIdx * p.B + i.val)).any id by
    cases h <;> simp [extractFreeTreeAt, FreeSlotTree.hasFree]]
  cases hhd : (BitString.positions _).head? with
  | none => simpa [BitString.positions, List.any_eq_false, List.mem_ofFn] using hhd
  | some c =>
    have hc := BitString.mem_positions.mp (List.mem_of_head? hhd)
    simp [c.isLt.ne, List.mem_ofFn, ← hc]

private theorem extractFreeTreeAt_succ_post {p : FreeTreeParams} {h nodeIdx slot occBit : ℕ}
    {s s₁ : Memory.State} (hv : p.Valid s.frontier) (hh : h + 1 < 6)
    (hbd : (nodeIdx + 1) * p.B ^ (h + 2) ≤ (p.maxNodeIdx + 1) * p.B)
    (hc_lt : slot / p.B ^ (h + 1) < p.B) (hs1_fr : s₁.frontier = s.frontier)
    (hs1_eq : ∀ fc', (fc' + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B →
      extractFreeTreeAt p s₁.mem h fc' =
        if fc' = nodeIdx * p.B + slot / p.B ^ (h + 1) then
          (extractFreeTreeAt p s.mem h (nodeIdx * p.B + slot / p.B ^ (h + 1))).setSlot
            (occBit &&& 1 == 0) (slot % p.B ^ (h + 1))
        else extractFreeTreeAt p s.mem h fc')
    (hs1_top : ∀ a, a ∈ p.levelRegion (h + 1) → s₁.mem a = s.mem a) :
    let powH := p.B ^ (h + 1)
    let childOff := slot / powH
    let childNode := nodeIdx * p.B + childOff
    let sumBit := if firstZeroNodePure p h childNode p.B s₁.mem = p.B then 1 else 0
    let mem₂ := writeBitSlice (p.frp.base + p.offTree + (h + 1) * p.regWords)
      ((nodeIdx * p.B + childOff) / p.frp.w) ((nodeIdx * p.B + childOff) % p.frp.w)
      1 p.frp.w s₁.mem sumBit
    ∀ fc', (fc' + 1) * p.B ^ (h + 2) ≤ (p.maxNodeIdx + 1) * p.B →
      extractFreeTreeAt p mem₂ (h + 1) fc' =
        if fc' = nodeIdx then
          (extractFreeTreeAt p s.mem (h + 1) nodeIdx).setSlot (occBit &&& 1 == 0) slot
        else extractFreeTreeAt p s.mem (h + 1) fc' := by
  intro powH childOff childNode sumBit mem₂ fc' hfc'
  have ha := valid_arith hv
  have hbm {nd} (hnd : (nd + 1) * p.B ^ (h + 2) ≤ (p.maxNodeIdx + 1) * p.B) :=
    Nat.mul_le_mul_right p.B (Nat.succ_le_succ (node_le_maxNodeIdx hv.B_pos hnd))
  have hsub := writeBitSlice_subset_level (lvl := h + 1) (hs1_fr.symm ▸ hv) (hbm hbd) hc_lt
  have hch_eq (fc'') (hfc'' : (fc'' + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B) :
      extractFreeTreeAt p mem₂ h fc'' = extractFreeTreeAt p s₁.mem h fc'' :=
    extractFreeTreeAt_congr_levels (hs1_fr.symm ▸ hv) (Nat.lt_of_succ_lt hh) (fun l hl a haL =>
      have hne {x} (hx : x ∈ p.levelRegion (h + 1)) (he : a = x) : False := by
        simp only [FreeTreeParams.levelRegion, Set.mem_Ico] at haL hx; stride_omega
      writeBitSlice_outside (hne (hsub ⟨le_rfl, Nat.lt_add_of_pos_right two_pos⟩))
        (hne (hsub ⟨Nat.le_succ _, Nat.lt_succ_self _⟩))) hfc''
  split_ifs with heq
  · subst heq
    simp only [extractFreeTreeAt, FreeSlotTree.setSlot, Nat.pow_pos hv.B_pos, hc_lt, ↓reduceDIte]
    congr 1 <;> funext i
    · by_cases hi : i.val = childOff
      · have := hs1_eq childNode (child_bd_le ⟨childOff, hc_lt⟩ hbd)
        have := @firstZeroNodePure_eq_B_iff_hasFree_false p h childNode s₁.mem
        rw [hi, memBit_writeBitSlice_self ha.1 (by grind : sumBit < 2)]
        grind
      · rw [memBit_writeBitSlice_ne ha.1 fun h => hi (Nat.add_left_cancel h)]
        simp [hi, childOff, powH, memBit, hs1_top _ (mem_level_of_in_bounds hv (hbm hbd) i.isLt)]
    · rw [hch_eq _ (child_bd_le i hbd), hs1_eq _ (child_bd_le i hbd)]
      grind [Function.update_apply, Fin.ext_iff, Nat.mul_add_inj_right i.isLt hc_lt]
  · dsimp only [extractFreeTreeAt]
    congr 1 <;> funext i
    · rw [memBit_writeBitSlice_ne ha.1 fun h => heq (Nat.mul_add_inj_right i.isLt hc_lt h).1]
      simp [memBit, hs1_top _ (mem_level_of_in_bounds hv (hbm hfc') i.isLt)]
    · rw [hch_eq _ (child_bd_le i hfc'), hs1_eq _ (child_bd_le i hfc'),
        ite_eq_right fun h => heq (Nat.mul_add_inj_right i.isLt hc_lt h).1]

private def treeLevelsRegion (p : FreeTreeParams) (h : ℕ) : Set ℕ :=
  Set.Ico (p.frp.base + p.offTree) (p.frp.base + p.offTree + (h + 1) * p.regWords)

private theorem levelRegion_subset_treeLevelsRegion {p : FreeTreeParams} {lvl h : ℕ}
    (hlh : lvl ≤ h) :
    p.levelRegion lvl ⊆ treeLevelsRegion p h := fun _ hx => by
  simp only [FreeTreeParams.levelRegion, treeLevelsRegion, Set.mem_Ico] at hx ⊢
  stride_omega

private theorem treeLevelsRegion_mono {p : FreeTreeParams} {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) :
    treeLevelsRegion p h₁ ⊆ treeLevelsRegion p h₂ := fun _ hx => by
  simp only [treeLevelsRegion, Set.mem_Ico] at hx ⊢
  stride_omega

private theorem frTablesRep_after_levels {p : FreeTreeParams} {h : ℕ}
    {s s₁ : Memory.State} (hh : h ≤ 5)
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p.frp s.mem)
    (hmod : Memory.Modifies (treeLevelsRegion p h) s s₁) :
    FRTablesRep p.frp s₁.mem :=
  hrep.congr (valid_arith hv).1 fun a haFR =>
    (hmod.mem_eq_of_disjoint (hv.disj_tree_fr.mono_left (treeLevelsRegion_mono hh))
      (by grind [FRTablesParams.allRegion, FRTablesParams.popRegion, FRTablesParams.selRegion,
        FRTablesParams.kickRegion, hv.frp_valid.pop_in_bounds,
        hv.frp_valid.sel_in_bounds, hv.frp_valid.kick_in_bounds]) haFR).symm

private theorem freeTreeSetAt_zero_ft {p : FreeTreeParams} {nodeIdx slot occBit : ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed p.frp.w s) (hv : p.Valid s.frontier)
    (hbd : (nodeIdx + 1) * p.B ^ 1 ≤ (p.maxNodeIdx + 1) * p.B) (hsl : slot < p.B ^ 1) :
    Memory.FramedTriple p.frp.w s (freeTreeSetAtGenProg 0 (p, (nodeIdx, (slot, occBit))))
      (7 * p.nodeChunks + 8) (treeLevelsRegion p 0) fun _ t =>
        t.frontier = s.frontier ∧ Memory.WellFormed p.frp.w t ∧
        (∀ fc', (fc' + 1) * p.B ^ 1 ≤ (p.maxNodeIdx + 1) * p.B →
          extractFreeTreeAt p t.mem 0 fc' =
            if fc' = nodeIdx then
              (extractFreeTreeAt p s.mem 0 nodeIdx).setSlot (occBit &&& 1 == 0) slot
            else extractFreeTreeAt p s.mem 0 fc') := by
  have ha := valid_arith hv
  have hnd := node_le_maxNodeIdx hv.B_pos hbd
  rw [Nat.pow_one] at hsl hbd
  have hpre := nodeReadBitSlicePre (lvl := 0) (len := 1) hv (by decide) hnd hsl
    (Nat.one_le_of_lt hv.frp_valid.two_le_b)
  have hsub := writeBitSlice_subset_level (lvl := 0) hv hbd hsl
  simp only [Nat.zero_mul, Nat.add_zero] at hpre hsub
  have hwr := (framedTriple_writeBitSliceGen (val := occBit &&& 1) hwf hpre).frame_mono
    (hsub.trans (levelRegion_subset_treeLevelsRegion le_rfl))
  unfold freeTreeSetAtGenProg
  simp only [hnd, hsl, ↓reduceIte, true_and, pure_bind] at hwr ⊢
  refine hwr.mono (Nat.le_add_left _ _) fun _ t ht => ?_
  subst ht
  refine ⟨rfl, ⟨hwf.frontier_fits, fun a =>
    BitPackedArray.writeBitSlice_lt_two_pow ha.1 hwf.mem_fits _ a⟩, fun fc' _ => ?_⟩
  have hlt2 : occBit &&& 1 < 2 := Nat.and_two_pow_sub_one_lt _ 1
  split_ifs with heq
  · subst heq
    dsimp only [extractFreeTreeAt, FreeSlotTree.setSlot]
    congr 1
    funext i
    by_cases hi : i.val = slot
    · rw [hi, memBit_writeBitSlice_self ha.1 hlt2 s.mem]
      grind
    · rw [memBit_writeBitSlice_ne ha.1 (fun h => hi (Nat.add_left_cancel h)) s.mem]
      simp [hi]
  · dsimp only [extractFreeTreeAt]
    congr 1
    funext i
    exact congrArg (! ·) (memBit_writeBitSlice_ne ha.1
      (fun h => heq (Nat.mul_add_inj_right i.isLt hsl h).1) s.mem)

private theorem framedTriple_freeTreeSetAt : ∀ h : ℕ, h < 6 →
    ∀ {p : FreeTreeParams} {nodeIdx slot occBit : ℕ} {s : Memory.State},
      Memory.WellFormed p.frp.w s → p.Valid s.frontier → FRTablesRep p.frp s.mem →
      (nodeIdx + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B → slot < p.B ^ (h + 1) →
      Memory.FramedTriple p.frp.w s (freeTreeSetAtGenProg h (p, (nodeIdx, (slot, occBit))))
        ((h + 1) * (7 * p.nodeChunks + 8)) (treeLevelsRegion p h) fun _ t =>
          t.frontier = s.frontier ∧ Memory.WellFormed p.frp.w t ∧
          (∀ fc', (fc' + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B →
            extractFreeTreeAt p t.mem h fc' =
              if fc' = nodeIdx then
                (extractFreeTreeAt p s.mem h nodeIdx).setSlot (occBit &&& 1 == 0) slot
              else extractFreeTreeAt p s.mem h fc')
  | 0, _, _, _, _, _, _, hwf, hv, _, hbd, hsl => by
    simpa only [Nat.zero_add, Nat.one_mul] using freeTreeSetAt_zero_ft hwf hv hbd hsl
  | h + 1, hh, p, nodeIdx, slot, occBit, s, hwf, hv, hrep, hbd, hsl => by
    have hnd := node_le_maxNodeIdx hv.B_pos hbd
    have hc : slot / p.B ^ (h + 1) < p.B :=
      (Nat.div_lt_iff_lt_mul (Nat.pow_pos hv.B_pos)).mpr (by simpa [Nat.pow_succ'] using hsl)
    have hch := child_le_maxNodeIdx hv.B_pos hc hbd
    obtain ⟨_, s₁, _, _, ih_eq, ih_mod, hfr1, hwf1, hs1_eq⟩ := (framedTriple_freeTreeSetAt h
      (by omega) hwf hv hrep (child_bd_le ⟨_, hc⟩ hbd)
      (Nat.mod_lt _ (Nat.pow_pos hv.B_pos))).exists_eq
    have hv₁ : p.Valid s₁.frontier := hfr1.symm ▸ hv
    have hrep₁ := frTablesRep_after_levels (by omega) hv hrep ih_mod
    have hpow := (powLitProg_framedTriple p.frp.w (h + 1) p.B s).mono
      (Q' := fun res t => res = p.B ^ (h + 1) ∧ t = s) le_rfl fun _ _ h => ⟨h.2, h.1⟩
    have hnfz := (nodeFirstZero_framedTriple (lvl := h)
      (nodeIdx := nodeIdx * p.B + slot / p.B ^ (h + 1)) hv₁ hrep₁ (by omega) hch).2.mono
      (Q' := fun res t => res =
        firstZeroNodePure p h (nodeIdx * p.B + slot / p.B ^ (h + 1)) p.B s₁.mem ∧ t = s₁)
      le_rfl fun _ _ h => ⟨h.2, h.1⟩
    have hwr := (framedTriple_writeBitSliceGen
      (val := if firstZeroNodePure p h (nodeIdx * p.B + slot / p.B ^ (h + 1)) p.B s₁.mem = p.B
        then 1 else 0) hwf1
      (nodeReadBitSlicePre (len := 1) hv₁ hh hnd hc
        (Nat.one_le_of_lt hv.frp_valid.two_le_b))).frame_mono
      ((writeBitSlice_subset_level hv₁ (Nat.mul_le_mul_right p.B (Nat.succ_le_succ hnd)) hc).trans
        (levelRegion_subset_treeLevelsRegion le_rfl))
    have ih_eq' := ih_eq.frame_mono (treeLevelsRegion_mono (Nat.le_succ h))
    unfold freeTreeSetAtGenProg
    refine (?_ : Memory.FramedTriple p.frp.w s _ (0 + ((h + 1) * (7 * p.nodeChunks + 8) +
        (5 * p.nodeChunks + 4))) _ _).mono (by stride_omega) fun _ _ => id
    framed_triple_step
    simp only [hnd, hc, hch, and_self, ↓reduceIte]
    iterate 2 framed_triple_step
    simp only [pure_bind]
    refine hwr.mono le_rfl fun _ t ht => ?_
    subst ht
    exact ⟨hfr1, ⟨hwf1.frontier_fits, fun a =>
      BitPackedArray.writeBitSlice_lt_two_pow (valid_arith hv).1 hwf1.mem_fits _ a⟩,
      extractFreeTreeAt_succ_post hv hh hbd hc hfr1 hs1_eq fun a haL => ih_mod.mem_eq_of_not_mem
        (by have := level_bound_of_valid hv hh
            simp only [FreeTreeParams.levelRegion, Set.mem_Ico] at haL; omega)
        fun haT => by
          simp only [FreeTreeParams.levelRegion, treeLevelsRegion, Set.mem_Ico] at haL haT; omega⟩

/-- Frontier-bounded `RealizesBounded .exact` certificate for `freeTreeSetAtGenProg`. -/
theorem realizesBounded_freeTreeSetAt : ∀ h : ℕ, h < 6 →
    RealizesBounded .exact (freeTreeSetAtGenProg h)
      (appendWords freeTreeParamsWords (WordEncoding.encode (α := ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (p, nodeIdx, slot, _) s => p.frp.w = w ∧ p.Valid s.frontier ∧
        (nodeIdx + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B ∧ slot < p.B ^ (h + 1) ∧
        FRTablesRep p.frp s.mem)
      (fun _ _ => 0)
  | 0, _ => by
    change RealizesBounded .exact
      (fun d : FreeTreeParams × (ℕ × (ℕ × ℕ)) =>
        freeTreeSetAtGenProg 0 (d.1, (d.2.1, (d.2.2.1, d.2.2.2)))) _ _ _ _
    simp only [freeTreeSetAtGenProg]
    realize [realizesBounded_writeBitSliceGen]
    all_goals
      rcases d with ⟨p, nodeIdx, slot, occBit⟩
      dsimp only at *
      obtain ⟨rfl, hv, hbd, hsl, _⟩ := h
      have ha := valid_arith hv
      have hnd := node_le_maxNodeIdx hv.B_pos hbd
      rw [Nat.pow_one] at hbd hsl
      first
        | omega
        | fits [hmem.frontier_fits, hv.tree_in_bounds,
            (node_bit_lt_total hbd hsl).trans hv.maxNode_fit]
        | (have hpre := nodeReadBitSlicePre (lvl := 0) (len := 1) hv (by decide) hnd hsl
             (Nat.one_le_of_lt hv.frp_valid.two_le_b)
           simp only [Nat.zero_mul, Nat.add_zero] at hpre
           exact ⟨hpre.1, rfl, hpre.2.2.1, hpre.2.2.2.1, hpre.2.2.2.2⟩)
  | k + 1, hh => by
    change RealizesBounded .exact
      (fun d : FreeTreeParams × (ℕ × (ℕ × ℕ)) =>
        freeTreeSetAtGenProg (k + 1) (d.1, (d.2.1, (d.2.2.1, d.2.2.2)))) _ _ _ _
    simp only [freeTreeSetAtGenProg]
    realize [realizesBounded_powLit (k + 1), realizesBounded_freeTreeSetAt k (by omega),
      realizesBounded_nodeFirstZero, realizesBounded_writeBitSliceGen]
    all_goals (
      rcases d with ⟨p, nodeIdx, slot, occBit⟩
      dsimp only at *
      obtain ⟨rfl, hv, hbd, hsl, hrep⟩ := h
      have ha := valid_arith hv
      have hnd := node_le_maxNodeIdx hv.B_pos hbd
      obtain ⟨hp5, _, h26⟩ := freeTreeAt_w_bounds hv hh
      have hco : slot / p.B ^ (k + 1) < p.B :=
        (Nat.div_lt_iff_lt_mul (Nat.pow_pos hv.B_pos)).mpr (by simpa [Nat.pow_succ'] using hsl)
      have hch := child_le_maxNodeIdx hv.B_pos hco hbd
      have hbd' := child_bd_le (p := p) (h := k) ⟨_, hco⟩ hbd
      have hft := framedTriple_freeTreeSetAt k (by omega) hmem hv hrep hbd'
        (Nat.mod_lt slot (Nat.pow_pos hv.B_pos)) (occBit := occBit)
      have hv₁ : p.Valid _ := hft.post.1.symm ▸ hv
      have hrep₁ := frTablesRep_after_levels (by omega) hv hrep hft.modifies
      have hnfz := nodeFirstZero_framedTriple (lvl := k) hv₁ hrep₁ (by omega) hch
      have hnfz_st := hnfz.2.post.1
      simp only [powLit_clientState_zero p.frp.w, powLit_clientResult_zero p.frp.w,
        clientState_width p.frp.w] at *)
    all_goals first
      | exact hv | exact hv₁ | exact hrep | exact hrep₁ | exact ha.1 | exact hp5 | exact hbd'
      | exact hnfz.1.1 | exact Nat.one_lt_two_pow ha.1.ne' | exact (by omega : k < 6).trans h26
      | exact (Nat.pow_pos hv.B_pos).ne' | exact Nat.mod_lt _ (Nat.pow_pos hv.B_pos)
      | exact (node_bit_lt_total (Nat.mul_le_mul_right _ (Nat.succ_le_succ hnd)) hco).trans
          hv.maxNode_fit
      | stride_omega [hv.tree_in_bounds, hmem.frontier_fits]
      | (rw [hnfz_st]
         have hpre := nodeReadBitSlicePre (len := 1) hv₁ hh hnd hco
           (Nat.one_le_of_lt hv.frp_valid.two_le_b)
         exact ⟨hpre.1, rfl, hpre.2.2.1, hpre.2.2.2.1, hpre.2.2.2.2⟩)

/-- Frontier-bounded `RealizesBounded .exact` certificate for `freeTreeSetGenProg`. -/
theorem realizesBounded_freeTreeSetGen :
    RealizesBounded .exact freeTreeSetGenProg
      (appendWords freeTreeParamsWords (WordEncoding.encode (α := ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (p, treeIdx, slot, _) s => p.frp.w = w ∧ p.Valid s.frontier ∧
        (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B ∧ slot < p.B ^ 6 ∧
        FRTablesRep p.frp s.mem)
      (fun _ _ => 0) :=
  realizesBounded_freeTreeSetAt 5 (by decide)

/-- Deterministic `O(nodeChunks)` Word-RAM specification for `freeTreeSetGenProg`. -/
theorem framedTriple_freeTreeSetGen {p : FreeTreeParams} {treeIdx slot occBit : ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed p.frp.w s) (hv : p.Valid s.frontier)
    (hrep : FRTablesRep p.frp s.mem)
    (htree : (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B) (hsl : slot < p.B ^ 6) :
    Memory.FramedTriple p.frp.w s (freeTreeSetGenProg (p, (treeIdx, (slot, occBit))))
      (6 * (7 * p.nodeChunks + 8)) p.treeRegion fun _ t =>
        t.frontier = s.frontier ∧ Memory.WellFormed p.frp.w t ∧
        (∀ fc', (fc' + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B →
          extractFreeTree p t.mem fc' =
            if fc' = treeIdx then
              (extractFreeTree p s.mem treeIdx).setSlot (occBit &&& 1 == 0) slot
            else extractFreeTree p s.mem fc') :=
  framedTriple_freeTreeSetAt 5 (by decide) hwf hv hrep htree hsl

/-- Pure specification corollary of `framedTriple_freeTreeSetGen`. -/
theorem freeTreeSetGenProg_spec {p : FreeTreeParams} {treeIdx slot occBit : ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed p.frp.w s) (hv : p.Valid s.frontier)
    (hrep : FRTablesRep p.frp s.mem)
    (htree : (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B) (hsl : slot < p.B ^ 6) :
    (Memory.spec p.frp.w).ValidHistory s
        ((Memory.spec p.frp.w).clientHistory s
          (freeTreeSetGenProg (p, (treeIdx, (slot, occBit))))) ∧
      extractFreeTree p ((Memory.spec p.frp.w).clientState s
        (freeTreeSetGenProg (p, (treeIdx, (slot, occBit))))).mem treeIdx =
        (extractFreeTree p s.mem treeIdx).setSlot (occBit &&& 1 == 0) slot := by
  have h := framedTriple_freeTreeSetGen hwf hv hrep htree hsl (occBit := occBit)
  exact ⟨h.validHistory, by simpa using h.post.2.2 treeIdx htree⟩

end Cslib.DataStructure.Dictionary.WordRAM.RadixFreeTree

end
