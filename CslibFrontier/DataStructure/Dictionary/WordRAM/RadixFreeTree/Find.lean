/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.KickTree.Metadata
public import CslibFrontier.DataStructure.Dictionary.WordRAM.FourRussiansProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.RadixFreeTree.Layout
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.StrideOmega

/-!
# Least Free-Slot and Aligned-Range Search for Height-5 `B`-ary `RadixFreeTree`

This module implements and verifies the deterministic `O(nodeChunks)` Word-RAM search routines
`freeTreeFindGenProg` and `freeTreeFindInRangeGenProg` over
`Cslib.DataStructure.Dictionary.WordRAM.RadixFreeTree.Layout` and
`BitPackedArray.readBitSliceGenProg`.

## Main definitions

* `freeTreeFindAtGenProg`, `freeTreeFindGenProg`: recursive height-`h` and height-`5`
  deterministic `O(nodeChunks)` least free-slot lookup programs (`p.B ^ 6` if full).
* `freeTreeFindInRangeGenProg`: deterministic `O(nodeChunks)` aligned-bin free-slot search
  (`binSz = 0` searches the whole tree via `freeTreeFindGenProg`; `0 < binSz ≤ p.frp.b` scans the
  aligned bin of `hintSlot` via `readBitSliceGenProg` and `lookupFirstZeroSliceProg`).

## Main results

* `realizesBounded_freeTreeFindAt`, `realizesBounded_freeTreeFindGen`,
  `realizesBounded_freeTreeFindInRangeGen`: `RealizesBounded .exact` (`¬ReadsWidth`) certificates.
* `framedTriple_freeTreeFindGen`, `framedTriple_freeTreeFindInRangeGen`,
  `freeTreeFindGenProg_spec`, `freeTreeFindInRangeGenProg_spec`: `Memory.FramedTriple` and pure
  functional correctness specifications.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.RadixFreeTree

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.FourRussians

/-! ## Section 1: Least Free-Slot Lookup (`freeTreeFindGenProg`) -/

/-- Recursive height-`h` `freeTreeFind` program returning the least free slot `< p.B ^ (h + 1)`,
or `p.B ^ (h + 1)` if no free slot exists. -/
def freeTreeFindAtGenProg : (h : ℕ) → FreeTreeParams × ℕ → Memory.Prog ℕ
  | 0, (p, nodeIdx) =>
    if nodeIdx ≤ p.maxNodeIdx then nodeFirstZeroProg ((p, 0), nodeIdx)
    else pure p.B
  | h + 1, (p, nodeIdx) => do
    let powH ← powLitProg (h + 1) p.B
    if nodeIdx ≤ p.maxNodeIdx then do
      let c ← nodeFirstZeroProg ((p, h + 1), nodeIdx)
      if c < p.B then do
        let childOff ← freeTreeFindAtGenProg h (p, nodeIdx * p.B + c)
        if childOff < powH then pure (c * powH + childOff)
        else pure (p.B * powH)
      else pure (p.B * powH)
    else pure (p.B * powH)

/-- Deterministic `O(nodeChunks)` Word-RAM subroutine finding the least free slot of tree
`treeIdx` (`p.B ^ 6` if full). -/
def freeTreeFindGenProg : FreeTreeParams × ℕ → Memory.Prog ℕ :=
  freeTreeFindAtGenProg 5

/-- Frontier-bounded `RealizesBounded .exact` certificate for `freeTreeFindAtGenProg h`. -/
theorem realizesBounded_freeTreeFindAt : ∀ h : ℕ, h < 6 →
    RealizesBounded .exact (freeTreeFindAtGenProg h)
      (appendWords freeTreeParamsWords wordWords) (WordEncoding.encode (α := ℕ))
      (fun w (p, nodeIdx) s => p.frp.w = w ∧ p.Valid s.frontier ∧
        (nodeIdx + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B ∧
        FRTablesRep p.frp s.mem)
      (fun _ _ => 0)
  | 0, hh => by
    change RealizesBounded .exact
      (fun d : FreeTreeParams × ℕ => freeTreeFindAtGenProg 0 (d.1, d.2)) _ _ _ _
    simp only [freeTreeFindAtGenProg]
    realize [realizesBounded_nodeFirstZero]
    all_goals
      rcases d with ⟨p, nodeIdx⟩
      dsimp only at *
      obtain ⟨rfl, hv, hbd, hrep⟩ := h
      first
        | exact rfl | exact hv | exact hrep
        | exact (nodeFirstZero_framedTriple hv hrep hh (node_le_maxNodeIdx hv.B_pos hbd)).1.1
  | k + 1, hh => by
    change RealizesBounded .exact
      (fun d : FreeTreeParams × ℕ => freeTreeFindAtGenProg (k + 1) (d.1, d.2)) _ _ _ _
    simp only [freeTreeFindAtGenProg]
    realize [realizesBounded_powLit (k + 1), realizesBounded_nodeFirstZero,
      realizesBounded_freeTreeFindAt k (by omega)]
    all_goals (
      rcases d with ⟨p, nodeIdx⟩
      dsimp only at *
      obtain ⟨rfl, hv, hbd, hrep⟩ := h
      have ha := valid_arith hv
      have hnd := node_le_maxNodeIdx hv.B_pos hbd
      obtain ⟨hp5, hp6, h26⟩ := freeTreeAt_w_bounds hv hh
      have hnfz := nodeFirstZero_framedTriple hv hrep hh hnd
      have hnfz_st : (Memory.spec 0).clientState s (nodeFirstZeroProg ((p, k + 1), nodeIdx)) = s :=
        (clientState_width p.frp.w _ _).symm.trans hnfz.2.post.1
      simp only [powLit_clientState_zero p.frp.w, powLit_clientResult_zero p.frp.w, hnfz_st] at *)
    all_goals first
      | exact hv | exact hrep | exact ha.1 | exact hp5 | exact hnfz.1.1
      | exact (by omega : k + 1 < 6).trans h26
      | exact (child_le_maxNodeIdx hv.B_pos (by assumption) hbd).trans_lt
          (Nat.lt_of_succ_lt ha.2.2.2.2.1)
      | exact child_bd_le (p := p) (h := k) ⟨_, by assumption⟩ hbd
      | stride_omega [show p.B ^ (k + 2) = p.B * p.B ^ (k + 1) from Nat.pow_succ']

/-- Frontier-bounded `RealizesBounded .exact` certificate for `freeTreeFindGenProg`. -/
theorem realizesBounded_freeTreeFindGen :
    RealizesBounded .exact freeTreeFindGenProg
      (appendWords freeTreeParamsWords wordWords) (WordEncoding.encode (α := ℕ))
      (fun w (p, treeIdx) s => p.frp.w = w ∧ p.Valid s.frontier ∧
        (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B ∧
        FRTablesRep p.frp s.mem)
      (fun _ _ => 0) :=
  realizesBounded_freeTreeFindAt 5 (by decide)

private theorem framedTriple_freeTreeFindAt : ∀ h : ℕ, h < 6 →
    ∀ {p : FreeTreeParams} {nodeIdx : ℕ} {s : Memory.State},
      p.Valid s.frontier → FRTablesRep p.frp s.mem →
      (nodeIdx + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B →
      (extractFreeTreeAt p s.mem h nodeIdx).Valid →
      Memory.FramedTriple p.frp.w s (freeTreeFindAtGenProg h (p, nodeIdx))
        ((h + 1) * (5 * p.nodeChunks)) ∅ fun res t =>
          t = s ∧ res = ((extractFreeTreeAt p s.mem h nodeIdx).findFree?).getD (p.B ^ (h + 1))
  | 0, hh, p, nodeIdx, s, hv, hrep, hbd, _ => by
    have hnd := node_le_maxNodeIdx hv.B_pos hbd
    unfold freeTreeFindAtGenProg
    simp only [hnd, ↓reduceIte]
    refine (nodeFirstZero_framedTriple (lvl := 0) (nodeIdx := nodeIdx) hv hrep hh hnd).2.mono
      (by omega) fun _ _ h => ⟨h.1, ?_⟩
    rw [h.2, firstZeroNodePure_eq_head?, Nat.pow_one]
    simp only [extractFreeTreeAt, FreeSlotTree.findFree?, Nat.zero_mul, Nat.add_zero]
    cases (BitString.positions _).head? <;> rfl
  | h + 1, hh, p, nodeIdx, s, hv, hrep, hbd, hvalid => by
    have hnd := node_le_maxNodeIdx hv.B_pos hbd
    have hpow := (powLitProg_framedTriple p.frp.w (h + 1) p.B s).mono
      (Q' := fun res t => res = p.B ^ (h + 1) ∧ t = s) le_rfl fun _ _ h => ⟨h.2, h.1⟩
    set c := firstZeroNodePure p (h + 1) nodeIdx p.B s.mem
    have hnfz := (nodeFirstZero_framedTriple (lvl := h + 1) (nodeIdx := nodeIdx)
      hv hrep hh hnd).2.mono (Q' := fun res t => res = c ∧ t = s)
      le_rfl fun _ _ h => ⟨h.2, h.1⟩
    set f : Fin p.B → Bool := fun i =>
      !memBit (p.frp.base + p.offTree + (h + 1) * p.regWords) p.frp.w s.mem (nodeIdx * p.B + i.val)
    have hc_eq : c = match (BitString.positions f).head? with
      | some j => j.val
      | none => p.B := firstZeroNodePure_eq_head?
    unfold freeTreeFindAtGenProg
    cases hhead : (BitString.positions f).head? with
    | none =>
      rw [hhead] at hc_eq
      dsimp only [f] at hhead
      framed_triple [hnd, hc_eq, Nat.lt_irrefl]
      · exact ⟨rfl, by simp [extractFreeTreeAt, FreeSlotTree.findFree?, hhead, Nat.pow_succ']⟩
      · stride_omega
    | some j =>
      rw [hhead] at hc_eq
      have hch_has : (extractFreeTreeAt p s.mem h (nodeIdx * p.B + j.val)).hasFree = true :=
        (hvalid.2 j).symm.trans (BitString.mem_positions.mp (List.mem_of_head? hhead))
      dsimp only [f] at hhead
      obtain ⟨slot, hfind⟩ := FreeSlotTree.findFree?_complete _ (hvalid.1 j) hch_has
      have hlt := FreeSlotTree.isFree_lt _ _ (FreeSlotTree.findFree?_sound _ (hvalid.1 j) hfind)
      have ih := (framedTriple_freeTreeFindAt h (by omega) hv hrep
        (child_bd_le j hbd) (hvalid.1 j)).mono (Q' := fun res t => res = slot ∧ t = s)
        le_rfl fun _ _ ⟨ht, hr⟩ => ⟨by rw [hr, hfind, Option.getD_some], ht⟩
      framed_triple [hnd, hc_eq, j.isLt, hlt]
      · exact ⟨rfl, by simp [extractFreeTreeAt, FreeSlotTree.findFree?, hhead, hfind]⟩
      · stride_omega

/-- `Memory.FramedTriple` specification for `freeTreeFindGenProg`: returns the least free slot
`< p.B ^ 6` matching `FreeSlotTree.findFree?` (`p.B ^ 6` if full) within `42 * p.nodeChunks`. -/
theorem framedTriple_freeTreeFindGen {p : FreeTreeParams} {treeIdx : ℕ} {s : Memory.State}
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p.frp s.mem)
    (htree : (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B)
    (hvalid : (extractFreeTree p s.mem treeIdx).Valid) :
    Memory.FramedTriple p.frp.w s (freeTreeFindGenProg (p, treeIdx))
      (42 * p.nodeChunks) ∅ fun res t =>
        t = s ∧ res = ((extractFreeTree p s.mem treeIdx).findFree?).getD (p.B ^ 6) :=
  (framedTriple_freeTreeFindAt 5 (by decide) hv hrep htree hvalid).mono
    (by omega) fun _ _ h => h

/-- Pure specification corollary of `framedTriple_freeTreeFindGen`. -/
theorem freeTreeFindGenProg_spec {p : FreeTreeParams} {treeIdx : ℕ} {s : Memory.State}
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p.frp s.mem)
    (htree : (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B)
    (hvalid : (extractFreeTree p s.mem treeIdx).Valid) :
    (Memory.spec p.frp.w).ValidHistory s
        ((Memory.spec p.frp.w).clientHistory s (freeTreeFindGenProg (p, treeIdx))) ∧
      (Memory.spec 0).clientResult s (freeTreeFindGenProg (p, treeIdx)) =
        ((extractFreeTree p s.mem treeIdx).findFree?).getD (p.B ^ 6) ∧
      (Memory.spec 0).clientState s (freeTreeFindGenProg (p, treeIdx)) = s := by
  have h := framedTriple_freeTreeFindGen hv hrep htree hvalid
  exact ⟨h.validHistory, (clientResult_width p.frp.w _ _).symm.trans h.post.2,
    (clientState_width p.frp.w _ _).symm.trans h.post.1⟩

/-! ## Section 2: Aligned-Bin Free-Slot Search (`freeTreeFindInRangeGenProg`) -/

/-- Deterministic `O(nodeChunks)` aligned-bin free-slot search (`binSz = 0` searches the whole
tree via `freeTreeFindGenProg`; `0 < binSz ≤ p.frp.b` scans the `binSz`-aligned bin of `hintSlot`
in leaf level `0` using `readBitSliceGenProg` and `lookupFirstZeroSliceProg`, returning `p.B ^ 6`
if none free). -/
def freeTreeFindInRangeGenProg : FreeTreeParams × (ℕ × (ℕ × ℕ)) → Memory.Prog ℕ
  | (p, (treeIdx, (hintSlot, binSz))) => do
    if binSz = 0 then
      freeTreeFindGenProg (p, treeIdx)
    else
      let pow6 ← powLitProg 6 p.B
      if binSz ≤ p.frp.b ∧ hintSlot < pow6 ∧
          (treeIdx + 1) * pow6 ≤ (p.maxNodeIdx + 1) * p.B then do
        let binStart := (hintSlot / binSz) * binSz
        let rem := pow6 - binStart
        let len := if binSz ≤ rem then binSz else rem
        let bitIdx := treeIdx * pow6 + binStart
        let slice ← readBitSliceGenProg
          ((p.frp.base + p.offTree, (bitIdx / p.frp.w, bitIdx % p.frp.w)), (len, p.frp.w))
        let pos ← lookupFirstZeroSliceProg (p.frp, (slice, len))
        if pos < len then pure (binStart + pos) else pure pow6
      else pure pow6

private theorem binSlice_in_bounds {p : FreeTreeParams} {s : Memory.State}
    {treeIdx binStart : ℕ} (hv : p.Valid s.frontier)
    (htree : (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B)
    (hbs : binStart < p.B ^ 6) :
    (p.frp.base + p.offTree) + (treeIdx * p.B ^ 6 + binStart) / p.frp.w + 1 < s.frontier := by
  have hlt : treeIdx * p.B ^ 6 + binStart < (p.maxNodeIdx + 1) * p.B := by
    stride_omega [Nat.add_one_mul treeIdx (p.B ^ 6)]
  have hdiv2 := (Nat.add_le_add_right (Nat.div_le_div_right (c := p.frp.w) hlt.le) 2).trans
    hv.regWords_ge
  have := hv.tree_in_bounds
  omega

/-- Frontier-bounded `RealizesBounded .exact` certificate for `freeTreeFindInRangeGenProg`. -/
theorem realizesBounded_freeTreeFindInRangeGen :
    RealizesBounded .exact freeTreeFindInRangeGenProg
      (appendWords freeTreeParamsWords (WordEncoding.encode (α := ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ))
      (fun w (p, treeIdx, _, _) s => p.frp.w = w ∧ p.Valid s.frontier ∧
        (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B ∧ FRTablesRep p.frp s.mem)
      (fun _ _ => 0) := by
  realize [realizesBounded_freeTreeFindGen, realizesBounded_powLit 6,
    realizesBounded_readBitSliceGen, realizesBounded_lookupFirstZeroSlice]
  all_goals (
    rcases d with ⟨p, treeIdx, hintSlot, binSz⟩
    dsimp only at *
    obtain ⟨rfl, hv, htree, hrep⟩ := h
    have ha := valid_arith hv
    have htr_le := node_le_maxNodeIdx (h := 5) hv.B_pos htree
    try simp only [powLit_clientState_zero p.frp.w, powLit_clientResult_zero p.frp.w,
      clientState_readBitSliceGenProg] at *)
  all_goals first
    | exact hv.frp_valid | exact hv | exact hrep | exact htree
    | (have hbs := (Nat.div_mul_le_self hintSlot binSz).trans_lt (by assumption)
       refine ⟨ha.1, rfl, ?_, Nat.mod_lt _ ha.1, binSlice_in_bounds hv htree hbs⟩
       split_ifs <;> omega)
    | (have hbs := (Nat.div_mul_le_self hintSlot binSz).trans_lt (by assumption)
       split_ifs at * <;>
         stride_omega [hv.B6_lt, hv.maxNode_fit, hv.tree_in_bounds, hv.frp_valid.four_b_lt_w,
           hmem.frontier_fits, Nat.add_one_mul treeIdx (p.B ^ 6)])
    | stride_omega [hv.B6_lt, hv.maxNode_fit, hv.tree_in_bounds, hv.frp_valid.four_b_lt_w,
        hmem.frontier_fits, Nat.add_one_mul treeIdx (p.B ^ 6)]

private theorem findInRange_nonzero_ft {p : FreeTreeParams}
    {treeIdx binStart binSz frontier : ℕ} {s : Memory.State}
    (hv : p.Valid frontier) (hbz : binSz ≠ 0) (hbs_lt : binStart < p.B ^ 6)
    (hlen_le : min binSz (p.B ^ 6 - binStart) ≤ p.frp.b) :
    let len := min binSz (p.B ^ 6 - binStart)
    let bitIdx := treeIdx * p.B ^ 6 + binStart
    let slice := readBitSlice (p.frp.base + p.offTree) (bitIdx / p.frp.w) (bitIdx % p.frp.w)
      len p.frp.w s.mem
    let fz := firstZeroSliceEntry p.frp.b len slice
    (if fz < len then binStart + fz else p.B ^ 6) =
      ((Fin.find? fun r : Fin (p.B ^ 6) =>
        (extractFreeTree p s.mem treeIdx).isFree r.val &&
          decide (binSz = 0 ∨ (binStart ≤ r.val ∧ r.val < binStart + binSz))).map
            Fin.val).getD (p.B ^ 6) := by
  intro len bitIdx slice fz
  rw [show (fun r : Fin (p.B ^ 6) => _) = fun r => if binStart ≤ r.val ∧ r.val < binStart + binSz
      then !slice.testBit (r.val - binStart) else false from funext fun r => by
    split_ifs with hr
    · dsimp only [slice, bitIdx]
      rw [testBit_readBitSlice (Nat.mod_lt _ (valid_arith hv).1)
          (hlen_le.trans (valid_arith hv).2.2.1) s.mem (by omega), Nat.mul_comm _ p.frp.w,
        Nat.div_add_mod, Nat.add_assoc (treeIdx * p.B ^ 6), Nat.add_sub_cancel' hr.1]
      simp [isFree_extractFreeTree hv.B_pos, r.isLt, memBit, hbz, hr]
    · simp [hbz, hr]]
  set wLen : Fin (2 ^ len) := ⟨slice % 2 ^ len, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  cases hs0 : FourRussians.select0 len wLen 0 with
  | none =>
    have h0 := Nat.not_lt.mpr (List.getElem?_eq_none_iff.mp hs0)
    rw [show Fin.find? _ = none from Fin.find?_eq_none_iff.mpr fun r => by
      split_ifs with hr
      · have hj : r.val - binStart < len := by omega
        simpa [BitString.mem_positions, BitString.equivFin_symm_apply, wLen,
          Nat.testBit_mod_two_pow, hj] using
          (h0 ∘ List.length_pos_of_mem : (⟨r.val - binStart, hj⟩ : Fin len) ∉ _)
      · rfl]
    simp [fz, firstZeroSliceEntry, wLen, hs0, not_lt.mpr (show len ≤ p.frp.b from hlen_le)]
  | some j₀ =>
    have h0 := Nat.not_lt.mpr (FourRussians.rank0_select0 len wLen 0 j₀ hs0).le
    rw [show Fin.find? _ = some ⟨binStart + j₀.val, by grind⟩ from Fin.find?_eq_some_iff.mpr ⟨by
      simpa [wLen, Nat.testBit_mod_two_pow, j₀.isLt, j₀.isLt.trans_le (Nat.min_le_left _ _)] using
        FourRussians.select0_sound len wLen 0 j₀ hs0,
    fun r hr => by
      split_ifs with hr'
      · have hk : r.val - binStart < j₀.val := by grind
        simpa [List.mem_filter, List.mem_range, hk, wLen, Nat.testBit_mod_two_pow,
          hk.trans j₀.isLt] using (h0 ∘ List.length_pos_of_mem : r.val - binStart ∉ _)
      · rfl⟩]
    simp [fz, firstZeroSliceEntry, wLen, hs0, j₀.isLt]

/-- `Memory.FramedTriple` specification for `freeTreeFindInRangeGenProg`: returns the least
free slot in `[binStart, binStart + binSz)` when `0 < binSz ≤ p.frp.b` (or globally when
`binSz = 0`), returning `p.B ^ 6` if none is free, within `42 * p.nodeChunks` charges. -/
theorem framedTriple_freeTreeFindInRangeGen {p : FreeTreeParams} {treeIdx hintSlot binSz : ℕ}
    {s : Memory.State} (hv : p.Valid s.frontier) (hrep : FRTablesRep p.frp s.mem)
    (htree : (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B)
    (hvalid : (extractFreeTree p s.mem treeIdx).Valid)
    (hbin : binSz = 0 ∨ (binSz ≤ p.frp.b ∧ hintSlot < p.B ^ 6)) :
    let binStart := (hintSlot / binSz) * binSz
    Memory.FramedTriple p.frp.w s
      (freeTreeFindInRangeGenProg (p, (treeIdx, (hintSlot, binSz))))
      (42 * p.nodeChunks) ∅ fun res t =>
        t = s ∧
        res = ((Fin.find? fun r : Fin (p.B ^ 6) =>
          (extractFreeTree p s.mem treeIdx).isFree r.val &&
            decide (binSz = 0 ∨ (binStart ≤ r.val ∧ r.val < binStart + binSz))).map
              Fin.val).getD (p.B ^ 6) := by
  intro binStart
  by_cases hbz : binSz = 0
  · subst hbz
    unfold freeTreeFindInRangeGenProg
    simp only [↓reduceIte]
    refine (framedTriple_freeTreeFindGen hv hrep htree hvalid).mono le_rfl fun _ _ h => ⟨h.1, ?_⟩
    rw [h.2, FreeSlotTree.findFree?_eq_fin_find? hvalid]
    simp
  · obtain rfl | ⟨hbs, hhs⟩ := hbin
    · exact absurd rfl hbz
    · have hbs_lt : binStart < p.B ^ 6 := (Nat.div_mul_le_self hintSlot binSz).trans_lt hhs
      have hlen_le : min binSz (p.B ^ 6 - binStart) ≤ p.frp.b := (Nat.min_le_left _ _).trans hbs
      let len := min binSz (p.B ^ 6 - binStart)
      let bitIdx := treeIdx * p.B ^ 6 + binStart
      let slice := readBitSlice (p.frp.base + p.offTree) (bitIdx / p.frp.w) (bitIdx % p.frp.w)
        len p.frp.w s.mem
      have hpow := (powLitProg_framedTriple p.frp.w 6 p.B s).mono
        (Q' := fun res t => res = p.B ^ 6 ∧ t = s) le_rfl fun _ _ h => ⟨h.2, h.1⟩
      have hps := (framedTriple_readBitSliceGen (w := p.frp.w) (k := len) (wVal := p.frp.w)
        (bOff := bitIdx % p.frp.w) (binSlice_in_bounds hv htree hbs_lt)).mono
        (Q' := fun res t => res = slice ∧ t = s) le_rfl fun _ _ h => ⟨h.2, h.1⟩
      have hfz := (framedTriple_lookupFirstZeroSlice (x := slice) hv.frp_valid hrep hlen_le).mono
        (Q' := fun res t => res = firstZeroSliceEntry p.frp.b len slice ∧ t = s)
        le_rfl fun _ _ h => ⟨h.2, h.1⟩
      have hlen_min : (if binSz ≤ p.B ^ 6 - (hintSlot / binSz) * binSz
          then binSz else p.B ^ 6 - (hintSlot / binSz) * binSz) = len := by grind
      have hnc : 1 ≤ p.nodeChunks := Nat.pos_of_mul_pos_right (hv.B_pos.trans_le hv.B_le_chunks)
      unfold freeTreeFindInRangeGenProg
      simp only [hbz, ↓reduceIte]
      refine (Memory.FramedTriple.mono (c := 0 + (2 + (2 + 0))) ?_ (by omega) fun _ _ => id)
      framed_triple_step
      simp only [hbs, hhs, htree, and_self, ↓reduceIte, hlen_min]
      iterate 2 framed_triple_step
      have heq := findInRange_nonzero_ft (treeIdx := treeIdx) (s := s) hv hbz hbs_lt hlen_le
      dsimp only at heq
      simp only [hbz] at heq
      split_ifs at heq ⊢ <;> exact Memory.FramedTriple.pure ⟨rfl, heq⟩

/-- Pure specification corollary of `framedTriple_freeTreeFindInRangeGen`. -/
theorem freeTreeFindInRangeGenProg_spec {p : FreeTreeParams} {treeIdx hintSlot binSz : ℕ}
    {s : Memory.State} (hv : p.Valid s.frontier) (hrep : FRTablesRep p.frp s.mem)
    (htree : (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B)
    (hvalid : (extractFreeTree p s.mem treeIdx).Valid)
    (hbin : binSz = 0 ∨ (binSz ≤ p.frp.b ∧ hintSlot < p.B ^ 6)) :
    let binStart := (hintSlot / binSz) * binSz
    (Memory.spec p.frp.w).ValidHistory s ((Memory.spec p.frp.w).clientHistory s
        (freeTreeFindInRangeGenProg (p, (treeIdx, (hintSlot, binSz))))) ∧
      (Memory.spec 0).clientResult s
        (freeTreeFindInRangeGenProg (p, (treeIdx, (hintSlot, binSz)))) =
        ((Fin.find? fun r : Fin (p.B ^ 6) =>
          (extractFreeTree p s.mem treeIdx).isFree r.val &&
            decide (binSz = 0 ∨ (binStart ≤ r.val ∧ r.val < binStart + binSz))).map
              Fin.val).getD (p.B ^ 6) ∧
      (Memory.spec 0).clientState s
        (freeTreeFindInRangeGenProg (p, (treeIdx, (hintSlot, binSz)))) = s := by
  have h := framedTriple_freeTreeFindInRangeGen hv hrep htree hvalid hbin
  exact ⟨h.validHistory, (clientResult_width p.frp.w _ _).symm.trans h.post.2,
    (clientState_width p.frp.w _ _).symm.trans h.post.1⟩

end Cslib.DataStructure.Dictionary.WordRAM.RadixFreeTree

end
