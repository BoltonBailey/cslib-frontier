/-
Copyright (c) 2026 Jesse Alama, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Heap
public import CslibFrontier.DataStructure.BTree.WordRAM.Loops
import CslibFrontier.DataStructure.BTree.WordRAM.CopyUpper
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.NatFarkas

/-!
# Proactive Full-Child Split Subprogram (`splitChildCode`)

Internal Word-RAM subroutine used privately by `InsertLoop` (never re-exported publicly by
`CslibFrontier.DataStructure.BTree.WordRAM`): splits a full `(2 * t - 1)`-key child `c` of a
non-full internal parent `u` at child index `slot`, shifting parent keys/values/children and
promoting the median key into `u` (`memSplitChild`).
-/

public section

namespace Cslib.DataStructure.BTree.WordRAM

open Cslib.WordRAM Cslib.DataStructure
open Reg

private def splitChildPre1 : Code .standard 20 := ram[
  rSrc ← rCur * rStride;
  rSrc ← rBase + rSrc;
  rSrc ← rSrc + rOne;
  rSrc ← rSrc + rOne;
  rSrc ← rSrc + rOne;
  rSrc ← rSrc + rOne;
  rDst ← rNumK;
  rLim ← rNumK - rSlot ]

private def splitChildPre3 : Code .standard 20 := ram[
  ⟪advanceSrc⟫;
  rDst ← rNumK + rOne ]

private def splitChildPost : Code .standard 20 := ram[
  rSrc ← rChild * rStride;
  rSrc ← rBase + rSrc;
  rSrc ← rSrc + rOne;
  rSrc ← rSrc + rOne;
  rDst ← rCur * rStride;
  rDst ← rBase + rDst;
  rDst ← rDst + rOne;
  rDst ← rDst + rOne;
  rLim ← rDeg - rOne;
  rTmp1 ← rSrc + rOne;
  rTmp1 ← rTmp1 + rOne;
  rTmp1 ← rTmp1 + rLim;
  rTmp2 ← *rTmp1;
  rTmp1 ← rDst + rOne;
  rTmp1 ← rTmp1 + rOne;
  rTmp1 ← rTmp1 + rSlot;
  *rTmp1 ← rTmp2;
  rTmp1 ← rSrc + rDeg;
  rTmp1 ← rTmp1 + rDeg;
  rTmp1 ← rTmp1 + rOne;
  rTmp1 ← rTmp1 + rLim;
  rTmp2 ← *rTmp1;
  rTmp1 ← rDst + rDeg;
  rTmp1 ← rTmp1 + rDeg;
  rTmp1 ← rTmp1 + rOne;
  rTmp1 ← rTmp1 + rSlot;
  *rTmp1 ← rTmp2;
  rTmp1 ← rDst + rDeg;
  rTmp1 ← rTmp1 + rDeg;
  rTmp1 ← rTmp1 + rDeg;
  rTmp1 ← rTmp1 + rDeg;
  rTmp1 ← rTmp1 + rSlot;
  rTmp1 ← rTmp1 + rOne;
  *rTmp1 ← rCnt;
  rNumK ← rNumK + rOne;
  rTmp1 ← rDst + rOne;
  *rTmp1 ← rNumK;
  rCnt ← rCnt + rOne;
  rTmp1 ← rBase + rOne;
  *rTmp1 ← rCnt ]

private def splitChildShifts : Code .standard 20 := ram[
  ⟪splitChildPre1⟫;
  ⟪shiftLoop⟫;
  ⟪advanceSrc⟫;
  ⟪shiftLoop⟫;
  ⟪splitChildPre3⟫;
  ⟪shiftLoop⟫ ]

/-- Split full child `rChild = c` of non-full internal parent `rCur = u` at child slot `rSlot`
(`memSplitChild`). -/
def splitChildCode : Code .standard 20 := ram[
  ⟪copyUpperCode⟫;
  ⟪splitChildShifts⟫;
  ⟪splitChildPost⟫ ]

/-- Specification of `splitChildCode`, realizing `memSplitChild base t u m slot c cnt` in
`75 * t + 115` instructions. -/
theorem splitChildCode_spec {w base capNodes t u m slot c cnt : ℕ} {x : Data 20}
    (ht : 2 ≤ t) (hu_lt : u < cnt) (hc_lt : c < cnt) (huc : u ≠ c) (hcap : cnt + 1 ≤ capNodes)
    (hm_le : m ≤ 2 * t - 2) (hslot : slot ≤ m)
    (hbdd : x.Bounded w) (hfit : Fits w (base + arenaWords t capNodes))
    (hz0 : x.regs rZero = 0) (ho : x.regs rOne = 1)
    (hbase : x.regs rBase = base) (hdeg : x.regs rDeg = t)
    (hstride : x.regs rStride = 6 * t)
    (hcur : x.regs rCur = u) (hnk : x.regs rNumK = m)
    (hslot_reg : x.regs rSlot = slot) (hchild : x.regs rChild = c) (hcnt : x.regs rCnt = cnt) :
    ∃ y, ExecWithin w splitChildCode x y (75 * t + 115) ∧
      y.Bounded w ∧
      y.mem = memSplitChild base t u m slot c cnt x.mem ∧
      Modifies (Block.mk base (arenaWords t capNodes)).footprint x.mem y.mem ∧
      y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
      y.regs rBase = base ∧ y.regs rDeg = t ∧ y.regs rStride = 6 * t ∧
      y.regs rKey = x.regs rKey ∧ y.regs rVal = x.regs rVal ∧
      y.regs rActive = x.regs rActive ∧
      y.regs rCur = u ∧ y.regs rSlot = slot ∧ y.regs rChild = c ∧
      y.regs rNumK = m + 1 ∧ y.regs rCnt = cnt + 1 := by
  have hna_u := nodeAddr_eq_add base t u
  have hna_c := nodeAddr_eq_add base t c
  set au := nodeAddr base t u
  set ac := nodeAddr base t c
  have hsep_uc : au + 6 * t ≤ ac ∨ ac + 6 * t ≤ au := nodeAddr_sep base t huc
  have hsep_cz := nodeAddr_add_le_of_lt (base := base) (t := t) hc_lt
  have hau_le := nodeAddr_add_le_arena (base := base) (capNodes := capNodes) (u := u)
    (by nat_farkas) (o := 6 * t) le_rfl
  have hac_le := nodeAddr_add_le_arena (base := base) (capNodes := capNodes) (u := c)
    (by nat_farkas) (o := 6 * t) le_rfl
  have hcap_le : base + 2 + capNodes ≤ base + arenaWords t capNodes := by
    nat_farkas [Nat.le_mul_of_pos_right capNodes
      (by nat_farkas [show nodeStride t = 6 * t from rfl] : 0 < nodeStride t),
      show arenaWords t capNodes = 2 + capNodes * nodeStride t from rfl]
  have ⟨hc_cap, hz_cap, hcz, hf_k, hf_v, hf_c, hcnt_le⟩ :
      c < capNodes ∧ cnt < capNodes ∧ c ≠ cnt ∧ Fits w (au + 2 + m) ∧
      Fits w (au + (2 * t + 1) + m) ∧ Fits w (au + 4 * t + (m + 1)) ∧ m - slot ≤ m + 1 :=
    ⟨by nat_farkas, by nat_farkas, by nat_farkas, by nat_farkas, by nat_farkas, by nat_farkas,
      by nat_farkas⟩
  apply WP.exists_execWithin
  refine WP.bounded hbdd ?_
  unfold splitChildCode
  wram_call (copyUpperCode_spec (capNodes := capNodes) ht hc_cap hz_cap hcz)
    with x₁ ⟨hb₁, hmem₁, -, hz₁, hkeep₁⟩
  wram_exec * (disch := nat_farkas_disch) [splitChildShifts, splitChildPre1, hna_u]
  wram_call (shiftLoop_spec (arrBase := au + 2) (upper := m) (count := m - slot)
      (hcount := Nat.sub_le m slot) (hf_arr := hf_k)) with x₃ ⟨hb₃, hmem₃, hreg₃⟩
  case hbdd => wram_bounded <;> nat_farkas
  simp only [Data.set_mem] at hmem₃
  wram_exec * (disch := nat_farkas_disch)
    [advanceSrc, id (by nat_farkas : au + 2 + t + t - 1 = au + (2 * t + 1))]
  wram_call (shiftLoop_spec (arrBase := au + (2 * t + 1)) (upper := m) (count := m - slot)
      (hcount := Nat.sub_le m slot) (hf_arr := hf_v)) with x₅ ⟨hb₅, hmem₅, hreg₅⟩
  case hbdd => wram_bounded <;> nat_farkas
  simp only [Data.set_mem] at hmem₅
  wram_exec * (disch := nat_farkas_disch)
    [splitChildPre3, advanceSrc, id (by nat_farkas : au + (2 * t + 1) + t + t - 1 = au + 4 * t)]
  wram_call (shiftLoop_spec (arrBase := au + 4 * t) (upper := m + 1) (count := m - slot)
      (hcount := hcnt_le) (hf_arr := hf_c)) with x₇ ⟨-, hmem₇, hreg₇⟩
  case hbdd => wram_bounded <;> nat_farkas
  simp only [Data.set_mem] at hmem₇
  have hx₇_c : ∀ o, 2 ≤ o → o < 6 * t → x₇.mem (ac + o) = x.mem (ac + o) := fun o hlo hhi => by
    have hso {a u c} (h1 : au ≤ a) (h2 : a + u < au + 6 * t) :
        ac + o < a + (u - c) + 1 ∨ a + u < ac + o :=
      hsep_uc.elim (fun _ => Or.inr (by nat_farkas)) fun _ => Or.inl (by nat_farkas)
    rw [hmem₇,
      shiftArrRight_outside _ _ _ _ (by nat_farkas) _ (hso (by nat_farkas) (by nat_farkas)),
      hmem₅, shiftArrRight_outside _ _ _ _ (by nat_farkas) _ (hso (by nat_farkas) (by nat_farkas)),
      hmem₃, shiftArrRight_outside _ _ _ _ (by nat_farkas) _ (hso (by nat_farkas) (by nat_farkas)),
      hmem₁]
    exact memCopyUpper_at_c hsep_cz o hlo hhi x.mem
  have hk_med : x₇.mem (ac + 2 + (t - 1)) = keyAt base t x.mem c (t - 1) := by
    simpa only [keyAt, Nat.add_assoc] using hx₇_c (2 + (t - 1)) (by nat_farkas) (by nat_farkas)
  have hv_med : x₇.mem (ac + (2 * t + 1) + (t - 1)) = valAt base t x.mem c (t - 1) := by
    simpa only [valAt, Nat.add_assoc] using
      hx₇_c (2 * t + 1 + (t - 1)) (by nat_farkas) (by nat_farkas)
  wram_exec * (disch := nat_farkas_disch) [splitChildPost, hna_c, hna_u, hk_med, hv_med,
    id (by nat_farkas : ac + 1 + 1 + (t - 1) = ac + 2 + (t - 1)),
    id (by nat_farkas : au + 1 + 1 = au + 2),
    id (by nat_farkas : ac + t + t + 1 = ac + (2 * t + 1)),
    id (by nat_farkas : au + t + t + 1 = au + (2 * t + 1)),
    id (by nat_farkas : au + t + t + t + t = au + 4 * t),
    id (by nat_farkas : au + 4 * t + slot + 1 = au + 4 * t + (slot + 1))]
  refine fun hb => ⟨by nat_farkas, hb, mem_and_modifies
    (by wram_simp (disch := nat_farkas_disch) [memSplitChild, hmem₇, hmem₅, hmem₃, hmem₁, au])
    (fun a ha => memSplitChild_outside ht hm_le hslot x.mem a
      (fun h => ha <| (Block.mem_footprint ..).mpr
        (show base ≤ a ∧ a < base + arenaWords t capNodes from ⟨by nat_farkas, by nat_farkas⟩))
      (outside_node_of_not_mem_arena (by nat_farkas) ha)
      (outside_node_of_not_mem_arena (by nat_farkas) ha)
      (outside_node_of_not_mem_arena (by nat_farkas) ha))
    (by wram_simp * (disch := nat_farkas_disch))⟩

private theorem keyAt_memSplitChild_eq_shift {base t u m slot c cnt i : ℕ} {mem : ℕ → ℕ}
    (ht : 2 ≤ t) (hm_le : m ≤ 2 * t - 2) (hi : i < m + 1) (hne : i ≠ slot) :
    keyAt base t (memSplitChild base t u m slot c cnt mem) u i =
      shiftArrRight (nodeAddr base t u + 2) m (m - slot) (memCopyUpper base t c cnt mem)
        (nodeAddr base t u + 2 + i) := by
  have hb := base_lt_nodeAddr base t u 0
  dsimp only [keyAt, memSplitChild]
  iterate 5 rw [Function.update_of_ne (by nat_farkas)]
  rw [shiftArrRight_outside _ _ _ _ (by nat_farkas) _ (Or.inl (by nat_farkas)),
    shiftArrRight_outside _ _ _ _ (by nat_farkas) _ (Or.inl (by nat_farkas))]

/-- Parent keys strictly before `slot` are unchanged by `memSplitChild`. -/
theorem keyAt_memSplitChild_lt {base t u m slot c cnt i : ℕ} {mem : ℕ → ℕ}
    (ht : 2 ≤ t) (hm_le : m ≤ 2 * t - 2) (hslot : slot ≤ m)
    (huc : u ≠ c) (huz : u ≠ cnt) (hi : i < slot) :
    keyAt base t (memSplitChild base t u m slot c cnt mem) u i = keyAt base t mem u i := by
  have hst : nodeStride t = 6 * t := rfl
  rw [keyAt_memSplitChild_eq_shift ht hm_le (by nat_farkas) (by nat_farkas),
    shiftArrRight_outside _ _ _ _ (by nat_farkas) _ (Or.inl (by nat_farkas))]
  exact memCopyUpper_outside ht mem _
    ((nodeAddr_sep base t huc).imp (fun _ => by nat_farkas) fun _ => by nat_farkas)
    ((nodeAddr_sep base t huz).imp (fun _ => by nat_farkas) fun _ => by nat_farkas)

/-- Parent keys strictly after `slot` shift right by `1` under `memSplitChild`. -/
theorem keyAt_memSplitChild_gt {base t u m slot c cnt i : ℕ} {mem : ℕ → ℕ}
    (ht : 2 ≤ t) (hm_le : m ≤ 2 * t - 2) (hslot : slot ≤ m)
    (huc : u ≠ c) (huz : u ≠ cnt) (hge : slot + 1 ≤ i) (hi : i < m + 1) :
    keyAt base t (memSplitChild base t u m slot c cnt mem) u i = keyAt base t mem u (i - 1) := by
  have hst : nodeStride t = 6 * t := rfl
  rw [keyAt_memSplitChild_eq_shift ht hm_le hi (by nat_farkas),
    shiftArrRight_shifted _ m (m - slot) _ (Nat.sub_le m slot) i
      ((Nat.sub_sub_self hslot).symm ▸ hge) (Nat.lt_succ_iff.mp hi)]
  exact memCopyUpper_outside ht mem _
    ((nodeAddr_sep base t huc).imp (fun _ => by nat_farkas) fun _ => by nat_farkas)
    ((nodeAddr_sep base t huz).imp (fun _ => by nat_farkas) fun _ => by nat_farkas)

theorem not_readsWidth_splitChildCode : ¬splitChildCode.ReadsWidth := by
  simp [splitChildCode, splitChildShifts, splitChildPre1, advanceSrc, splitChildPre3,
    splitChildPost, Code.ReadsWidth, Op.ReadsWidth, Op.bin, not_readsWidth_copyUpperCode,
    not_readsWidth_shiftLoop]

theorem isRandFree_splitChildCode : splitChildCode.IsRandFree := by
  simp [splitChildCode, splitChildShifts, splitChildPre1, advanceSrc, splitChildPre3,
    splitChildPost, Code.IsRandFree, isRandFree_copyUpperCode, isRandFree_shiftLoop]

end Cslib.DataStructure.BTree.WordRAM
