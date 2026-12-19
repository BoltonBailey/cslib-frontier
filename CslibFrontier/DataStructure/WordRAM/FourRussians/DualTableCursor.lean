/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.FourRussians.DualTableCursorCore
import CslibFrontier.Computability.WordRAM.SymbolicExec.Bounded
import CslibFrontier.DataStructure.WordRAM.FourRussians.DualTableCursorPhase1
import CslibFrontier.Tactic.UpdateSimp

/-!
# Incremental `O(1)`-Per-Tick Dual-Table Cursor (`DualTableCursor`)

Completes the worst-case `O(1)`-per-tick incremental shadow-bank builder on top of
`CslibFrontier.DataStructure.WordRAM.FourRussians.DualTableCursorCore`,
`CslibFrontier.DataStructure.WordRAM.FourRussians.DualTableCursorPhase`, and
`CslibFrontier.DataStructure.WordRAM.FourRussians.DualTableCursorPhase1`.

## Main definitions

* `DualBankSlot`, `DualBankSlot.activeBank`, `DualBankSlot.shadowBank`,
  `DualBankSlot.DisjointRegions`: descriptor and physical bank projections for pairing an active
  table bank with a disjoint incremental shadow build.

## Main results

* `cursorTickCode_execBounded`: single-tick execution preserving `CursorInv` within `B.tickCost`
  instructions (independent of `Lc`, `Lf`, and `w`) and strictly decreasing `ticksLeft` when
  `done = 0`.
* `cursorStepKCode_execBounded`, `cursorTicks_complete`: `b`-tick execution within
  `b * (B.tickCost + 3) + 6` instructions and completion establishing
  `(B.bank shadowBase w Lc Lf).Rep` when `ticksLeft ≤ b`.
* `DualBankSlot.activeRep_of_shadowUpdate`: active-bank preservation across disjoint shadow
  updates.
-/

public section

namespace Cslib.DataStructure.WordRAM.FourRussians

open Cslib.WordRAM
open Cslib.WordRAM.FourRussians

private theorem buildScr_gt_one {qTab : ℕ} (B : BankSpec qTab) : 1 < B.buildScr := by
  dsimp only [BankSpec.buildScr]
  exact Nat.lt_of_lt_of_le (by decide : 1 < 16) (Nat.le_add_left 16 _)

private theorem cursorDispatchCapAux_execBounded {qTab r w L shadowBase Lc Lf : ℕ}
    {B : BankSpec qTab} {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf)
    (t : Fin qTab) :
    let rCap := C.rTmp1
    let rCmp := C.rTmp2
    let rS0 := C.scr ⟨0, Nat.lt_trans Nat.zero_lt_one (buildScr_gt_one B)⟩
    let rS1 := C.scr ⟨1, buildScr_gt_one B⟩
    ∀ m (hm : m ≤ qTab), t.val < m → ∀ {x : Data r},
      x.regs C.rT = t.val → x.regs ctx.rLc = Lc → x.regs ctx.rLf = Lf →
      ∃ y, ExecBounded w L (cursorDispatchCapAux B C ctx.rLc ctx.rLf rCap rCmp rS0 rS1 m hm) x y
          (3 * m + 4) ∧
        y.mem = x.mem ∧ y.regs rCap = B.cap Lc Lf t ∧
        ∀ reg, reg ≠ rCap → reg ≠ rCmp → reg ≠ rS0 → reg ≠ rS1 → y.regs reg = x.regs reg
  | 0, _, hlt, _, _, _, _ => absurd hlt (Nat.not_lt_zero _)
  | m + 1, hm, hlt, x, hxt, hxlc, hxlf => by
    have : C.rT ≠ C.rTmp2 := C.scalar_inj (by decide)
    have ⟨_, hlc_ne, hlf_ne, _⟩ := C.scalar_disjoint ctx.hdis 10
    let x' := x.set C.rTmp2 m
    have hc : ExecBounded (B := .standard) w L (.op (.const C.rTmp2 m)) x x' 1 :=
      .const ((by omega : m < qTab).trans ctx.hq)
    have hx't : x'.regs C.rT = t.val := by update_simp [x'] using hxt
    have hx'lc : x'.regs ctx.rLc = Lc := by
      have : C.rTmp2 ≠ ctx.rLc := hlc_ne
      update_simp [x'] using hxlc
    have hx'lf : x'.regs ctx.rLf = Lf := by
      have : C.rTmp2 ≠ ctx.rLf := hlf_ne
      update_simp [x'] using hxlf
    have hx'm : x'.regs C.rTmp2 = m := by update_simp [x']
    have hs0_lt : 0 < B.buildScr := Nat.lt_trans Nat.zero_lt_one (buildScr_gt_one B)
    have hcap_lt_w : B.cap Lc Lf t < w :=
      (Nat.lt_succ_self _).trans_le
        ((Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le Nat.zero_lt_two B.hc2)).trans
          (ctx.hcap t).le)
    have hcap : Fits w (B.cap Lc Lf t) :=
      (Nat.lt_two_pow_self : _ < 2 ^ _).trans (Nat.pow_lt_pow_right one_lt_two hcap_lt_w)
    by_cases hmeq : m = t.val
    · have ht_fin : (⟨m, hm⟩ : Fin qTab) = t := Fin.ext hmeq
      have ⟨_, _, hs0_lf, _⟩ := C.scr_disjoint ctx.hdis ⟨0, hs0_lt⟩
      obtain ⟨y, hy_ex, hy_mem, hy_cap, hy_pres⟩ := bankCapCode_execBounded (L := L) B
        ⟨m, hm⟩ C.rTmp1 ctx.rLc ctx.rLf (C.scr ⟨0, hs0_lt⟩) (C.scr ⟨1, buildScr_gt_one B⟩)
        ctx.hw0 (C.scalar_ne_scr _ _) hs0_lf hx'lc hx'lf (ht_fin ▸ hcap)
      refine ⟨y, (hc.seq (.branch_pos (by simp only [Cond.Holds, hx't, hx'm, hmeq]) hy_ex)).mono
        (by omega), hy_mem, ht_fin ▸ hy_cap, fun reg h1 h2 h3 h4 => ?_⟩
      rw [hy_pres reg h1 h3 h4]
      update_simp [x']
    · obtain ⟨y, hy_ex, hy_mem, hy_cap, hy_pres⟩ := cursorDispatchCapAux_execBounded ctx t
        m (by omega) (by omega) hx't hx'lc hx'lf
      refine ⟨y, (hc.seq (.branch_neg (by
        simp only [Cond.Holds, hx't, hx'm, Ne.symm hmeq, not_false_eq_true])
        hy_ex)).mono (by omega), hy_mem, hy_cap, fun reg h1 h2 h3 h4 => ?_⟩
      rw [hy_pres reg h1 h2 h3 h4]
      update_simp [x']

private theorem cursorTicksLeft_advanceX {qTab : ℕ} (B : BankSpec qTab) (Lc Lf : ℕ)
    (t : Fin qTab) (k xVal : ℕ) (hx : xVal + 1 < 2 ^ k) :
    cursorTicksLeft B Lc Lf t.val k (xVal + 1) 0 0 0 + 1 =
      cursorTicksLeft B Lc Lf t.val k xVal 2 0 (2 ^ (B.cMax * (k + 1)) - 1) := by
  dsimp only [cursorTicksLeft]
  simp only [Nat.not_le_of_gt t.isLt, ↓reduceDIte, ↓reduceIte,
    show (2 : ℕ) ≠ 0 from by decide, show (2 : ℕ) ≠ 1 from by decide]
  have : 1 ≤ 2 ^ (B.cMax * (k + 1)) := Nat.one_le_two_pow
  rw [show 2 ^ (B.cMax * (k + 1)) - (2 ^ (B.cMax * (k + 1)) - 1) = 1 from by omega,
    show 2 ^ k - 1 - xVal = (2 ^ k - 1 - (xVal + 1)) + 1 from by omega, Nat.add_mul, Nat.one_mul]
  omega

private theorem cursorTicksLeft_advanceK {qTab : ℕ} (B : BankSpec qTab) (Lc Lf : ℕ)
    (t : Fin qTab) {k xVal : ℕ} (hk : k < B.cap Lc Lf t) (hx : xVal + 1 = 2 ^ k) :
    cursorTicksLeft B Lc Lf t.val (k + 1) 0 0 0 0 + 1 =
      cursorTicksLeft B Lc Lf t.val k xVal 2 0 (2 ^ (B.cMax * (k + 1)) - 1) := by
  dsimp only [cursorTicksLeft]
  simp only [Nat.not_le_of_gt t.isLt, ↓reduceDIte, ↓reduceIte,
    show (2 : ℕ) ≠ 0 from by decide, show (2 : ℕ) ≠ 1 from by decide, Fin.eta]
  have : 1 ≤ 2 ^ (B.cMax * (k + 1)) := Nat.one_le_two_pow
  have h2k : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  have herase : Finset.Ioo k (B.cap Lc Lf t + 1) =
      insert (k + 1) (Finset.Ioo (k + 1) (B.cap Lc Lf t + 1)) := Finset.ext fun j => by
    simp only [Finset.mem_Ioo, Finset.mem_insert]
    omega
  rw [show 2 ^ (B.cMax * (k + 1)) - (2 ^ (B.cMax * (k + 1)) - 1) = 1 from by omega,
    show 2 ^ k - 1 - xVal = 0 from by omega, Nat.zero_mul, herase,
    Finset.sum_insert (fun h => absurd (Finset.mem_Ioo.mp h).1 (Nat.lt_irrefl _)),
    show 1 + (2 ^ (B.cMax * (k + 1 + 1)) + 1) + 2 ^ (B.cMax * (k + 1 + 1)) +
        (2 ^ (k + 1) - 1 - 0) * (2 * 2 ^ (B.cMax * (k + 1 + 1)) + 2) =
      2 ^ (k + 1) * (2 * 2 ^ (B.cMax * (k + 1 + 1)) + 2) from by
      rw [show 1 + (2 ^ (B.cMax * (k + 1 + 1)) + 1) + 2 ^ (B.cMax * (k + 1 + 1)) =
          1 * (2 * 2 ^ (B.cMax * (k + 1 + 1)) + 2) from by ring, Nat.sub_zero, ← Nat.add_mul,
        Nat.add_sub_of_le h2k]]
  omega

private theorem cursorTicksLeft_advanceT {qTab : ℕ} (B : BankSpec qTab) (Lc Lf : ℕ)
    (t : Fin qTab) {k xVal : ℕ} (hk : k = B.cap Lc Lf t) (hx : xVal + 1 = 2 ^ k) :
    cursorTicksLeft B Lc Lf (t.val + 1) 0 0 0 0 0 + 1 ≤
      cursorTicksLeft B Lc Lf t.val k xVal 2 0 (2 ^ (B.cMax * (k + 1)) - 1) := by
  dsimp only [cursorTicksLeft]
  simp only [Nat.not_le_of_gt t.isLt, ↓reduceDIte, show (2 : ℕ) ≠ 0 from by decide,
    show (2 : ℕ) ≠ 1 from by decide, ↓reduceIte]
  have : 1 ≤ 2 ^ (B.cMax * (k + 1)) := Nat.one_le_two_pow
  have hIoo : ∑ k' ∈ Finset.Ioo k (B.cap Lc Lf t + 1),
      2 ^ k' * (2 * 2 ^ (B.cMax * (k' + 1)) + 2) = 0 :=
    Finset.sum_eq_zero fun k' hk' => by
      simp only [Finset.mem_Ioo] at hk'
      omega
  rw [show 2 ^ (B.cMax * (k + 1)) - (2 ^ (B.cMax * (k + 1)) - 1) = 1 from by omega,
    show 2 ^ k - 1 - xVal = 0 from by omega, Nat.zero_mul, hIoo]
  split_ifs with ht1
  · omega
  · let t' : Fin qTab := ⟨t.val + 1, Nat.lt_of_not_le ht1⟩
    let f : Fin qTab → ℕ := fun s =>
      4 * 2 ^ (B.cap Lc Lf s + 1) * 2 ^ (B.cMax * (B.cap Lc Lf s + 1))
    have hsplit : (∑ s : Fin qTab, if t.val < s.val then f s else 0) =
        f t' + ∑ s : Fin qTab, if t.val + 1 < s.val then f s else 0 := by
      rw [← Finset.add_sum_erase _ (fun s : Fin qTab => if t.val < s.val then f s else 0)
          (Finset.mem_univ t'), ite_eq_left (Nat.lt_succ_self t.val)]
      congr 1
      have hnir : ¬t.val + 1 < t'.val := Nat.lt_irrefl _
      rw [← Finset.add_sum_erase _ (fun s : Fin qTab => if t.val + 1 < s.val then f s else 0)
          (Finset.mem_univ t'), ite_eq_right hnir, zero_add]
      exact Finset.sum_congr rfl fun s hs => by
        have hne : s.val ≠ t.val + 1 := fun h => (Finset.mem_erase.mp hs).1 (Fin.ext h)
        split_ifs <;> omega
    have hsub := cursorTicksLeft_sub_le B Lc Lf t'
    dsimp only [t', f] at hsub hsplit
    rw [hsplit]
    simp only [Nat.zero_add, Nat.mul_one, Nat.pow_zero, Nat.sub_self, Nat.zero_mul,
      Nat.add_zero] at hsub ⊢
    omega

private theorem CursorCtx.fit_nextX {qTab r w L shadowBase Lc Lf : ℕ} {B : BankSpec qTab}
    {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf) (t : Fin qTab)
    {k xVal : ℕ} (hk : k ≤ B.cap Lc Lf t) (hxp : xVal + 1 ≤ 2 ^ k) :
    Fits w 1 ∧ Fits w (xVal + 1) := by
  have hlt_w : B.cap Lc Lf t + 1 < w :=
    (Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le Nat.zero_lt_two B.hc2)).trans_lt (ctx.hcap t)
  have hpk_fit : Fits w (2 ^ (B.cap Lc Lf t + 1)) := Nat.pow_lt_pow_right one_lt_two hlt_w
  have : 2 ^ k ≤ 2 ^ B.cap Lc Lf t := Nat.pow_le_pow_right two_pos hk
  have := ctx.hw1
  exact ⟨by fits, by fits⟩

private theorem CursorCtx.fit_2c {qTab r w L shadowBase Lc Lf : ℕ} {B : BankSpec qTab}
    {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf) (t : Fin qTab) :
    Fits w (2 ^ B.cMax) :=
  Nat.pow_lt_pow_right one_lt_two
    ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans_lt (ctx.hcap t))

private theorem CursorCtx.fit_nextK {qTab r w L shadowBase Lc Lf : ℕ} {B : BankSpec qTab}
    {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf) (t : Fin qTab)
    {k : ℕ} (hk_lt : k < B.cap Lc Lf t) :
    Fits w 2 ∧ Fits w (2 ^ B.cMax) ∧ Fits w (2 ^ (k + 1)) ∧
      Fits w (2 ^ (B.cMax * (k + 2))) := by
  have hcw := ctx.hcap t
  have hc_pos : 0 < B.cMax := Nat.lt_of_lt_of_le Nat.zero_lt_two B.hc2
  have hf2 : Fits w 2 := (by decide : 2 < 2 ^ 2).trans (Nat.pow_lt_pow_right one_lt_two
    ((B.hc2.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans_lt hcw))
  have hf2c : Fits w (2 ^ B.cMax) :=
    Nat.pow_lt_pow_right one_lt_two ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans_lt hcw)
  have hfpk1 : Fits w (2 ^ (k + 1)) := Nat.pow_lt_pow_right one_lt_two
    (((Nat.le_mul_of_pos_left _ hc_pos).trans (Nat.mul_le_mul_left _ (by omega))).trans_lt hcw)
  have hfsl1 : Fits w (2 ^ (B.cMax * (k + 2))) :=
    Nat.pow_lt_pow_right one_lt_two (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hcw)
  exact ⟨hf2, hf2c, hfpk1, hfsl1⟩

private theorem cursorAdvanceCode_isRegOnly {qTab r : ℕ} (B : BankSpec qTab) (C : CursorRegs B r)
    (rLc rLf : Fin r) : IsRegOnlyCode (cursorAdvanceCode B C rLc rLf) := by
  have hcap : ∀ m hm, IsRegOnlyCode (cursorDispatchCapAux B C rLc rLf C.rTmp1 C.rTmp2
      (C.scr ⟨0, Nat.lt_trans Nat.zero_lt_one (buildScr_gt_one B)⟩)
      (C.scr ⟨1, buildScr_gt_one B⟩) m hm) := by
    intro m hm
    induction m with
    | zero => trivial
    | succ m ih =>
      have hb : IsRegOnlyCode (bankCapCode B ⟨m, hm⟩ C.rTmp1 rLc rLf
          (C.scr ⟨0, Nat.lt_trans Nat.zero_lt_one (buildScr_gt_one B)⟩)
          (C.scr ⟨1, buildScr_gt_one B⟩)) := by
        dsimp only [bankCapCode]
        split_ifs
        · exact trivial
        · simp only [IsRegOnlyCode, IsRegOnlyOp]
          exact ⟨trivial, trivial, trivial, trivial⟩
      exact ⟨trivial, hb, ih (by omega)⟩
  dsimp only [cursorAdvanceCode, IsRegOnlyCode, IsRegOnlyOp]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, hcap qTab le_rfl,
    ⟨⟨trivial, trivial, trivial, trivial, trivial⟩,
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩⟩⟩

private theorem cursorAdvance_nextX {qTab r w L shadowBase Lc Lf : ℕ} {B : BankSpec qTab}
    {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf) (t : Fin qTab)
    {k xVal : ℕ} (hk : k ≤ B.cap Lc Lf t) (hxp : xVal + 1 < 2 ^ k)
    {x : Data r} (hx_x : x.regs C.rX = xVal) (hx_pk : x.regs C.rPowK = 2 ^ k) :
    let x1 := (((x.set C.rClearCur 0).set C.rPhase 0).set C.rTmp0 1).set C.rX (xVal + 1)
    ExecBounded w L (cursorAdvanceCode B C ctx.rLc ctx.rLf) x x1 (3 * qTab + 21) ∧
      x1.regs C.rClearCur = 0 ∧ x1.regs C.rPhase = 0 ∧ x1.regs C.rX = xVal + 1 ∧
      ∀ reg, reg ≠ C.rClearCur → reg ≠ C.rPhase → reg ≠ C.rTmp0 → reg ≠ C.rX →
        x1.regs reg = x.regs reg := by
  intro x1
  have hsc : Function.Injective C.scalar := fun _ _ h => by_contra fun hne => C.scalar_inj hne h
  have ⟨_, hx1_fit⟩ := ctx.fit_nextX t hk hxp.le
  dsimp only [CursorRegs.rClearCur, CursorRegs.rPhase, CursorRegs.rTmp0, CursorRegs.rX,
    CursorRegs.rPowK] at hx_x hx_pk ⊢
  have hrun : ExecWithin w (cursorAdvanceCode B C ctx.rLc ctx.rLf) x x1 5 := by
    dsimp only [cursorAdvanceCode, CursorRegs.rClearCur, CursorRegs.rPhase, CursorRegs.rTmp0,
      CursorRegs.rX, CursorRegs.rPowK]
    refine WP.execWithin ?_
    wram_exec [hx_x, hx_pk, hxp, fits_one (Nat.ne_of_gt ctx.hw1), hx1_fit]
    exact rfl
  refine ⟨(ExecBounded.of_execWithin_regOnly (cursorAdvanceCode_isRegOnly B C _ _) hrun).mono
      (by omega), by wram_simp [x1, CursorRegs.rClearCur, CursorRegs.rPhase, CursorRegs.rTmp0,
        CursorRegs.rX],
    by wram_simp [x1, CursorRegs.rClearCur, CursorRegs.rPhase, CursorRegs.rTmp0, CursorRegs.rX],
    by wram_simp [x1, CursorRegs.rX],
    fun reg h6 h5 h8 h2 => by wram_simp [x1, CursorRegs.rClearCur, CursorRegs.rPhase,
      CursorRegs.rTmp0, CursorRegs.rX, h6, h5, h8, h2]⟩

private theorem cursorAdvance_rollover {qTab r w L shadowBase Lc Lf : ℕ} {B : BankSpec qTab}
    {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf)
    (t : Fin qTab) {k xVal : ℕ} (hk : k ≤ B.cap Lc Lf t) (hxeq : xVal + 1 = 2 ^ k)
    {x : Data r} (hx_t : x.regs C.rT = t.val) (hx_k : x.regs C.rK = k)
    (hx_x : x.regs C.rX = xVal) (hx_pk : x.regs C.rPowK = 2 ^ k)
    (hx_sl : x.regs C.rScrLen = 2 ^ (B.cMax * (k + 1)))
    (hx_lc : x.regs ctx.rLc = Lc) (hx_lf : x.regs ctx.rLf = Lf) :
    ∃ y, ExecBounded w L (cursorAdvanceCode B C ctx.rLc ctx.rLf) x y (3 * qTab + 21) ∧
      y.mem = x.mem ∧ y.regs C.rClearCur = 0 ∧ y.regs C.rPhase = 0 ∧ y.regs C.rX = 0 ∧
      (if k < B.cap Lc Lf t then
        y.regs C.rT = t.val ∧ y.regs C.rK = k + 1 ∧ y.regs C.rPowK = 2 ^ (k + 1) ∧
          y.regs C.rScrLen = 2 ^ (B.cMax * (k + 2)) ∧ y.regs C.rDone = x.regs C.rDone
      else
        y.regs C.rT = t.val + 1 ∧ y.regs C.rK = 0 ∧ y.regs C.rPowK = 1 ∧
          y.regs C.rScrLen = 2 ^ B.cMax ∧
          y.regs C.rDone = (if t.val + 1 < qTab then x.regs C.rDone else 1)) ∧
      ∀ reg, (∀ j : Fin 11, C.scalar j ≠ reg) → (∀ j : Fin B.buildScr, C.scr j ≠ reg) →
        y.regs reg = x.regs reg := by
  have hsc : Function.Injective C.scalar := fun _ _ h => by_contra fun hne => C.scalar_inj hne h
  have hne_in : ∀ j : Fin 11, ctx.rLc ≠ C.scalar j ∧ ctx.rLf ≠ C.scalar j := fun j =>
    let ⟨_, hlc, hlf, _⟩ := C.scalar_disjoint ctx.hdis j
    ⟨hlc.symm, hlf.symm⟩
  have ⟨_, hx1_fit⟩ := ctx.fit_nextX t hk hxeq.le
  dsimp only [CursorRegs.rT, CursorRegs.rK, CursorRegs.rX, CursorRegs.rPowK, CursorRegs.rScrLen,
    CursorRegs.rPhase, CursorRegs.rClearCur, CursorRegs.rDone,
    CursorRegs.rTmp0] at hx_t hx_k hx_x hx_pk hx_sl ⊢
  refine ExecBounded.exists_of_wp_regOnly (cursorAdvanceCode_isRegOnly B C _ _) ?_
  dsimp only [cursorAdvanceCode, CursorRegs.rT, CursorRegs.rK, CursorRegs.rX, CursorRegs.rPowK,
    CursorRegs.rScrLen, CursorRegs.rPhase, CursorRegs.rClearCur, CursorRegs.rDone, CursorRegs.rTmp0]
  wram_exec [hx_x, hx_pk, hxeq, fits_one (Nat.ne_of_gt ctx.hw1), hx1_fit]
  let x2 := ((((x.set (C.scalar 6) 0).set (C.scalar 5) 0).set (C.scalar 8) 1).set (C.scalar 2)
    (2 ^ k)).set (C.scalar 2) 0
  have hx2_pres : ∀ reg, reg ≠ C.scalar 6 → reg ≠ C.scalar 5 → reg ≠ C.scalar 8 →
      reg ≠ C.scalar 2 → x2.regs reg = x.regs reg := fun reg h6 h5 h8 h2 => by wram_simp [x2]
  obtain ⟨x3, hx3_ex, hx3_mem, hx3_cap, hx3_pres⟩ := cursorDispatchCapAux_execBounded ctx t
    qTab le_rfl t.isLt (x := x2)
    ((hx2_pres _ (C.scalar_inj (by decide)) (C.scalar_inj (by decide)) (C.scalar_inj (by decide))
      (C.scalar_inj (by decide))).trans hx_t)
    ((hx2_pres _ (hne_in 6).1 (hne_in 5).1 (hne_in 8).1 (hne_in 2).1).trans hx_lc)
    ((hx2_pres _ (hne_in 6).2 (hne_in 5).2 (hne_in 8).2 (hne_in 2).2).trans hx_lf)
  refine WP.of_execWithin hx3_ex.toExecWithin ?_
  dsimp only [CursorRegs.rTmp1, CursorRegs.rTmp2] at hx3_cap hx3_pres ⊢
  have hx3_sc (j : Fin 11) (h9 : j ≠ 9 := by decide) (h10 : j ≠ 10 := by decide) :
      x3.regs (C.scalar j) = x2.regs (C.scalar j) :=
    hx3_pres _ (C.scalar_inj h9) (C.scalar_inj h10) (C.scalar_ne_scr j _) (C.scalar_ne_scr j _)
  have hx3_keep : ∀ reg, (∀ j : Fin 11, C.scalar j ≠ reg) →
      (∀ j : Fin B.buildScr, C.scr j ≠ reg) → x3.regs reg = x.regs reg := fun reg hs hr =>
    (hx3_pres reg (hs 9).symm (hs 10).symm (hr _).symm (hr _).symm).trans
      (hx2_pres reg (hs 6).symm (hs 5).symm (hs 8).symm (hs 2).symm)
  rcases lt_or_eq_of_le hk with hk_lt | hk_eq
  · have ⟨hf2, hf2c, hfpk1, hfsl1⟩ := ctx.fit_nextK t hk_lt
    have hk1_fit : Fits w (k + 1) := (Nat.lt_two_pow_self : k + 1 < 2 ^ (k + 1)).trans hfpk1
    wram_exec [x2, hx3_cap, hk_lt, hf2, hf2c, hfpk1, hfsl1, hk1_fit, hx3_sc, hx_t, hx_k, hx_pk,
      hx_sl, (pow_succ 2 k).symm,
      (by rw [← pow_add, ← Nat.mul_succ] :
        2 ^ (B.cMax * (k + 1)) * 2 ^ B.cMax = 2 ^ (B.cMax * (k + 2)))]
    refine ⟨hx3_mem, by wram_simp [x2, hx3_sc], by wram_simp [x2, hx3_sc],
      by wram_simp [x2, hx3_sc], ?_, fun reg hs hr => ?_⟩
    · simp only [hk_lt, ↓reduceIte]
      exact ⟨by wram_simp [x2, hx3_sc, hx_t], by wram_simp, by wram_simp, by wram_simp,
        by wram_simp [x2, hx3_sc]⟩
    · wram_simp [(hs 1).symm, (hs 10).symm, (hs 3).symm, (hs 4).symm]
      exact hx3_keep reg hs hr
  · have ht1_fit : Fits w (t.val + 1) := (by omega : t.val + 1 ≤ qTab).trans_lt ctx.hq
    wram_exec [x2, hx3_cap, hk_eq, Nat.lt_irrefl, fits_one (Nat.ne_of_gt ctx.hw1), ctx.fit_2c t,
      ht1_fit, ctx.hq, hx3_sc, hx_t, hx_k]
    all_goals
      refine ⟨hx3_mem, by wram_simp [x2, hx3_sc], by wram_simp [x2, hx3_sc],
        by wram_simp [x2, hx3_sc], ?_, fun reg hs hr => ?_⟩
    · simp only [hk_eq, Nat.lt_irrefl, ↓reduceIte]
      exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [x2, hx3_sc, *]⟩
    · wram_simp [(hs 1).symm, (hs 3).symm, (hs 4).symm, (hs 0).symm, (hs 10).symm]
      exact hx3_keep reg hs hr
    · simp only [hk_eq, Nat.lt_irrefl, ↓reduceIte]
      exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [*]⟩
    · wram_simp [(hs 7).symm, (hs 1).symm, (hs 3).symm, (hs 4).symm, (hs 0).symm, (hs 10).symm]
      exact hx3_keep reg hs hr

private theorem cursorPrev_nextK {qTab : ℕ} (B : BankSpec qTab) (shadowBase Lc Lf : ℕ)
    {t : Fin qTab} {k xVal : ℕ} (hx_lt : xVal < 2 ^ k) (hxeq : xVal + 1 = 2 ^ k)
    {mem : ℕ → ℕ}
    (hp2 : ∀ k' (x' : Fin (2 ^ k')), k' < k →
      mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k' x'.val) = B.subOps t k' x')
    (hp3 : ∀ x' (hx' : x' < xVal),
      mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k x') =
        B.subOps t k ⟨x', hx'.trans hx_lt⟩)
    (hcur : mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k xVal) =
      B.subOps t k ⟨xVal, hx_lt⟩) :
    ∀ k' (x' : Fin (2 ^ k')), k' < k + 1 →
      mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k' x'.val) = B.subOps t k' x' := by
  intro k' x' hk'
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hlt | rfl
  · exact hp2 k' x' hlt
  · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (by omega : x'.val < xVal + 1)) with heq | hlt
    · rw [show x' = ⟨xVal, hx_lt⟩ from Fin.ext heq, hcur]
    · exact hp3 x'.val hlt

private theorem cursorPrev_nextT {qTab : ℕ} (B : BankSpec qTab) (shadowBase Lc Lf : ℕ)
    {t : Fin qTab} {k xVal : ℕ} (hk_eq : k = B.cap Lc Lf t) (hx_lt : xVal < 2 ^ k)
    (hxeq : xVal + 1 = 2 ^ k) {mem : ℕ → ℕ}
    (hp1 : ∀ s : Fin qTab, s.val < t.val → ∀ k' (x' : Fin (2 ^ k')), k' ≤ B.cap Lc Lf s →
      mem (shadowBase + B.tableOffset Lc Lf s + prefixIndex k' x'.val) = B.subOps s k' x')
    (hp2 : ∀ k' (x' : Fin (2 ^ k')), k' < k →
      mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k' x'.val) = B.subOps t k' x')
    (hp3 : ∀ x' (hx' : x' < xVal),
      mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k x') =
        B.subOps t k ⟨x', hx'.trans hx_lt⟩)
    (hcur : mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k xVal) =
      B.subOps t k ⟨xVal, hx_lt⟩) :
    ∀ (s : Fin qTab), s.val ≤ t.val → ∀ k' (x' : Fin (2 ^ k')), k' ≤ B.cap Lc Lf s →
      mem (shadowBase + B.tableOffset Lc Lf s + prefixIndex k' x'.val) = B.subOps s k' x' := by
  intro s hs k' x' hk'
  rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hs) with hlt | heq
  · exact hp1 s hlt k' x' hk'
  · obtain rfl : s = t := Fin.ext heq
    rcases eq_or_lt_of_le (hk_eq.symm ▸ hk') with rfl | hlt'
    · exact cursorPrev_nextK B shadowBase Lc Lf hx_lt hxeq hp2 hp3 hcur k' x' (Nat.lt_succ_self k')
    · exact hp2 k' x' hlt'

private theorem cursorAdvanceCode_execBounded {qTab r w L shadowBase Lc Lf : ℕ}
    {B : BankSpec qTab} {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf)
    {t : Fin qTab} {k xVal : ℕ} (hk : k ≤ B.cap Lc Lf t) (hx_lt : xVal < 2 ^ k)
    {initMem : ℕ → ℕ} {z : Data r}
    (hb : z.Bounded w) (hsb : z.regs ctx.rShadowBase = shadowBase)
    (hlc : z.regs ctx.rLc = Lc) (hlf : z.regs ctx.rLf = Lf) (hw : z.regs ctx.rW = w)
    (henv : z.regs ∘ C.env = (B.bank shadowBase w Lc Lf).env)
    (hout : ∀ a, a < shadowBase ∨ shadowBase + B.extraWords Lc Lf ≤ a → z.mem a = initMem a)
    (hz_done : z.regs C.rDone = 0) (hz_t : z.regs C.rT = t.val) (hz_k : z.regs C.rK = k)
    (hz_x : z.regs C.rX = xVal) (hz_pk : z.regs C.rPowK = 2 ^ k)
    (hz_sl : z.regs C.rScrLen = 2 ^ (B.cMax * (k + 1)))
    (hp1 : ∀ s : Fin qTab, s.val < t.val → ∀ k' (x' : Fin (2 ^ k')), k' ≤ B.cap Lc Lf s →
      z.mem (shadowBase + B.tableOffset Lc Lf s + prefixIndex k' x'.val) = B.subOps s k' x')
    (hp2 : ∀ k' (x' : Fin (2 ^ k')), k' < k →
      z.mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k' x'.val) = B.subOps t k' x')
    (hp3 : ∀ x' (hx' : x' < xVal),
      z.mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k x') =
        B.subOps t k ⟨x', hx'.trans hx_lt⟩)
    (hz_cur : z.mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k xVal) =
      B.subOps t k ⟨xVal, hx_lt⟩)
    (hz_zero_all : ∀ a, shadowBase + B.tableWords Lc Lf ≤ a →
      a < shadowBase + B.extraWords Lc Lf → z.mem a = 0) :
    ∃ y ticksLeft',
      ExecBounded w L (cursorAdvanceCode B C ctx.rLc ctx.rLf) z y (3 * qTab + 21) ∧
      ticksLeft' + 1 ≤ cursorTicksLeft B Lc Lf t.val k xVal 2 0 (2 ^ (B.cMax * (k + 1)) - 1) ∧
      ctx.inv initMem ticksLeft' y := by
  by_cases hxp : xVal + 1 < 2 ^ k
  · obtain ⟨hy_ex, hy_cc, hy_ph, hy_x, hy_pres⟩ := cursorAdvance_nextX ctx t hk hxp hz_x hz_pk
    let y := (((z.set C.rClearCur 0).set C.rPhase 0).set C.rTmp0 1).set C.rX (xVal + 1)
    have hy_sc : ∀ (j : Fin 11), (h5 : j ≠ 5 := by decide) → (h6 : j ≠ 6 := by decide) →
        (h8 : j ≠ 8 := by decide) → (h2 : j ≠ 2 := by decide) →
        y.regs (C.scalar j) = z.regs (C.scalar j) := fun j h5 h6 h8 h2 =>
      hy_pres _ (C.scalar_inj h6) (C.scalar_inj h5) (C.scalar_inj h8) (C.scalar_inj h2)
    refine ⟨y, cursorTicksLeft B Lc Lf t.val k (xVal + 1) 0 0 0, hy_ex,
      (cursorTicksLeft_advanceX B Lc Lf t k xVal hxp).le,
      cursorInv_active_mk ctx (hy_ex.bounded hb) hsb hlc hlf hw henv hout
        (fun reg hs _ => hy_pres reg (hs 6).symm (hs 5).symm (hs 8).symm (hs 2).symm)
        ((hy_sc 7).trans hz_done) ((hy_sc 0).trans hz_t) ((hy_sc 1).trans hz_k) hy_x
        ((hy_sc 3).trans hz_pk) ((hy_sc 4).trans hz_sl) hy_ph hy_cc hk hxp hp1 hp2
        (fun x' hx' => (Nat.lt_succ_iff_lt_or_eq.mp hx').elim (hp3 x') fun h => h ▸ hz_cur)
        (Or.inl ⟨rfl, hz_zero_all⟩)⟩
  · have hxeq : xVal + 1 = 2 ^ k := by omega
    obtain ⟨y, hy_ex, hy_mem, hy_cc, hy_ph, hy_x, hy_post, hy_pres⟩ :=
      cursorAdvance_rollover ctx t hk hxeq hz_t hz_k hz_x hz_pk hz_sl hlc hlf
    by_cases hk_lt : k < B.cap Lc Lf t
    · simp only [hk_lt, ↓reduceIte] at hy_post
      obtain ⟨hy_t, hy_k, hy_pk, hy_sl, hy_done⟩ := hy_post
      exact ⟨y, cursorTicksLeft B Lc Lf t.val (k + 1) 0 0 0 0, hy_ex,
        (cursorTicksLeft_advanceK B Lc Lf t hk_lt hxeq).le,
        cursorInv_active_mk ctx (hy_ex.bounded hb) hsb hlc hlf hw henv (hy_mem ▸ hout) hy_pres
          (hy_done.trans hz_done) hy_t hy_k hy_x hy_pk hy_sl hy_ph hy_cc hk_lt
          (Nat.two_pow_pos _) (hy_mem ▸ hp1)
          (cursorPrev_nextK B shadowBase Lc Lf hx_lt hxeq (hy_mem ▸ hp2)
            (hy_mem ▸ hp3) (hy_mem ▸ hz_cur))
          (fun _ h0 => absurd h0 (Nat.not_lt_zero _)) (Or.inl ⟨rfl, hy_mem ▸ hz_zero_all⟩)⟩
    · have hk_eq : k = B.cap Lc Lf t := by omega
      simp only [hk_lt, ↓reduceIte] at hy_post
      obtain ⟨hy_t, hy_k, hy_pk, hy_sl, hy_done⟩ := hy_post
      obtain ⟨ysb, ylc, ylf, yw, yenv⟩ := cursorPres_inputs B C ctx.rShadowBase ctx.rLc ctx.rLf
        ctx.rW ctx.hdis hsb hlc hlf hw henv hy_pres
      have hprev_t := cursorPrev_nextT B shadowBase Lc Lf hk_eq hx_lt hxeq
        (hy_mem ▸ hp1) (hy_mem ▸ hp2) (hy_mem ▸ hp3) (hy_mem ▸ hz_cur)
      by_cases ht1 : t.val + 1 < qTab
      · simp only [ht1, ↓reduceIte] at hy_done
        have hy_sl' : y.regs C.rScrLen = 2 ^ (B.cMax * (0 + 1)) := by
          simpa only [Nat.zero_add, Nat.mul_one] using hy_sl
        exact ⟨y, cursorTicksLeft B Lc Lf (t.val + 1) 0 0 0 0 0, hy_ex,
          cursorTicksLeft_advanceT B Lc Lf t hk_eq hxeq,
          cursorInv_active_mk (t := ⟨t.val + 1, ht1⟩) ctx (hy_ex.bounded hb) hsb hlc hlf hw henv
            (hy_mem ▸ hout) hy_pres (hy_done.trans hz_done) hy_t hy_k hy_x hy_pk hy_sl' hy_ph
            hy_cc (Nat.zero_le _) Nat.one_pos (fun s hs => hprev_t s (Nat.lt_succ_iff.mp hs))
            (fun _ _ hk' => absurd hk' (Nat.not_lt_zero _))
            (fun _ h0 => absurd h0 (Nat.not_lt_zero _)) (Or.inl ⟨rfl, hy_mem ▸ hz_zero_all⟩)⟩
      · simp only [ht1, ↓reduceIte] at hy_done
        exact ⟨y, 0, hy_ex,
          (Nat.succ_le_succ (Nat.zero_le _)).trans (cursorTicksLeft_advanceT B Lc Lf t hk_eq hxeq),
          ⟨hy_ex.bounded hb, ysb, ylc, ylf, yw, yenv, hy_mem ▸ hout, Or.inl ⟨hy_done, rfl,
            fun s k' x' hk' => (StorageBackend.wordAligned_read ..).trans
              (hprev_t s (by omega) k' x' hk'), hy_mem ▸ hz_zero_all⟩⟩⟩

private theorem cursorPhase2_post {qTab r w L shadowBase Lc Lf : ℕ} {B : BankSpec qTab}
    {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf)
    {t : Fin qTab} {k xVal clearCur : ℕ} (hk : k ≤ B.cap Lc Lf t) (hx_lt : xVal < 2 ^ k)
    (hcc : clearCur < 2 ^ (B.cMax * (k + 1))) {initMem : ℕ → ℕ} {x z : Data r}
    (hb : z.Bounded w) (hsb : x.regs ctx.rShadowBase = shadowBase)
    (hlc : x.regs ctx.rLc = Lc) (hlf : x.regs ctx.rLf = Lf) (hw : x.regs ctx.rW = w)
    (henv : x.regs ∘ C.env = (B.bank shadowBase w Lc Lf).env)
    (hout : ∀ a, a < shadowBase ∨ shadowBase + B.extraWords Lc Lf ≤ a → x.mem a = initMem a)
    (hx_done : x.regs C.rDone = 0) (hx_t : x.regs C.rT = t.val) (hx_k : x.regs C.rK = k)
    (hx_x : x.regs C.rX = xVal) (hx_pk : x.regs C.rPowK = 2 ^ k)
    (hx_sl : x.regs C.rScrLen = 2 ^ (B.cMax * (k + 1))) (hx_ph : x.regs C.rPhase = 2)
    (hz_cc : z.regs C.rClearCur = clearCur + 1)
    (hz_mem : z.mem = Function.update x.mem (shadowBase + B.tableWords Lc Lf + clearCur) 0)
    (hz_pres : ∀ reg, reg ≠ C.rTmp0 → reg ≠ C.rTmp1 → reg ≠ C.rTmp2 → reg ≠ C.rClearCur →
      z.regs reg = x.regs reg)
    (hp1 : ∀ s : Fin qTab, s.val < t.val → ∀ k' (x' : Fin (2 ^ k')), k' ≤ B.cap Lc Lf s →
      x.mem (shadowBase + B.tableOffset Lc Lf s + prefixIndex k' x'.val) = B.subOps s k' x')
    (hp2 : ∀ k' (x' : Fin (2 ^ k')), k' < k →
      x.mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k' x'.val) = B.subOps t k' x')
    (hp3 : ∀ x' (hx' : x' < xVal),
      x.mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k x') =
        B.subOps t k ⟨x', hx'.trans hx_lt⟩)
    (hmem_cur : x.mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k xVal) =
      B.subOps t k ⟨xVal, hx_lt⟩)
    (hx_pref : ∀ a < clearCur, x.mem (shadowBase + B.tableWords Lc Lf + a) = 0)
    (hx_ab : ∀ a, shadowBase + B.tableWords Lc Lf + 2 ^ (B.cMax * (k + 1)) ≤ a →
      a < shadowBase + B.extraWords Lc Lf → x.mem a = 0) :
    ∃ y ticksLeft',
      ExecBounded w L
        (.branch (.lt C.rClearCur C.rScrLen) .skip (cursorAdvanceCode B C ctx.rLc ctx.rLf))
        z y (3 * qTab + 23) ∧
      ticksLeft' + 1 ≤ cursorTicksLeft B Lc Lf t.val k xVal 2 0 clearCur ∧
      ctx.inv initMem ticksLeft' y := by
  let scrBase := shadowBase + B.tableWords Lc Lf
  have hz_sc (j : Fin 11) (hj6 : j ≠ 6 := by decide) (h8 : j ≠ 8 := by decide)
      (h9 : j ≠ 9 := by decide) (h10 : j ≠ 10 := by decide) :
      z.regs (C.scalar j) = x.regs (C.scalar j) :=
    hz_pres _ (C.scalar_inj h8) (C.scalar_inj h9) (C.scalar_inj h10) (C.scalar_inj hj6)
  have hzp : ∀ reg, (∀ j : Fin 11, C.scalar j ≠ reg) → (∀ j : Fin B.buildScr, C.scr j ≠ reg) →
      z.regs reg = x.regs reg := fun reg hs _ =>
    hz_pres reg (hs 8).symm (hs 9).symm (hs 10).symm (hs 6).symm
  have hz_sl : z.regs C.rScrLen = 2 ^ (B.cMax * (k + 1)) := (hz_sc 4).trans hx_sl
  have hz_ne (a : ℕ) (ha : a ≠ scrBase + clearCur) : z.mem a = x.mem a := hz_mem ▸ by update_simp
  have hscr_le := (B.scrSlice_le_extraWords Lc Lf hk).2
  have hpfx_lt := prefixIndex_lt hk hx_lt
  have htab_le := B.tableOffset_add_le Lc Lf t
  obtain ⟨hp_z1, hp_z2, hp_z3⟩ := cursorPrev_of_mem_tab B shadowBase Lc Lf hx_lt
    (fun a ha => hz_ne a (by omega)) hp1 hp2 hp3
  have hz_cur : z.mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k xVal) =
      B.subOps t k ⟨xVal, hx_lt⟩ := (hz_ne _ (by omega)).trans hmem_cur
  have hz_pref' a (ha : a < clearCur + 1) : z.mem (scrBase + a) = 0 :=
    (Nat.lt_succ_iff_lt_or_eq.mp ha).elim (fun hlt => (hz_ne _ (by omega)).trans (hx_pref a hlt))
      fun h => h ▸ by rw [hz_mem, Function.update_self]
  have hz_out : ∀ a, a < shadowBase ∨ shadowBase + B.extraWords Lc Lf ≤ a → z.mem a = initMem a :=
    fun a ha => (hz_ne a (by rcases ha with h | h <;> omega)).trans (hout a ha)
  by_cases hcc_lt : clearCur + 1 < 2 ^ (B.cMax * (k + 1))
  · refine ⟨z, cursorTicksLeft B Lc Lf t.val k xVal 2 0 (clearCur + 1), (ExecBounded.branch_pos
        (by simp only [Cond.Holds, hz_sl, hz_cc, hcc_lt]) ExecBoundedExact.skip.within).mono
        (by omega), by
        simp only [cursorTicksLeft, Nat.not_le_of_gt t.isLt, ↓reduceDIte,
          show (2 : ℕ) ≠ 0 from by decide, show (2 : ℕ) ≠ 1 from by decide, ↓reduceIte]
        omega,
      cursorInv_active_mk ctx hb hsb hlc hlf hw henv hz_out hzp ((hz_sc 7).trans hx_done)
        ((hz_sc 0).trans hx_t) ((hz_sc 1).trans hx_k) ((hz_sc 2).trans hx_x)
        ((hz_sc 3).trans hx_pk) hz_sl ((hz_sc 5).trans hx_ph) hz_cc hk hx_lt hp_z1 hp_z2 hp_z3
        (Or.inr (Or.inr ⟨rfl, hcc_lt, hz_cur, hz_pref',
          fun a ha1 ha2 => (hz_ne a (by omega)).trans (hx_ab a ha1 ha2)⟩))⟩
  · have hz_zero_all a (ha1 : scrBase ≤ a) (ha2 : a < shadowBase + B.extraWords Lc Lf) :
        z.mem a = 0 :=
      if ha_scr : a < scrBase + 2 ^ (B.cMax * (k + 1)) then
        (by omega : scrBase + (a - scrBase) = a) ▸ hz_pref' _ (by omega)
      else (hz_ne a (by omega)).trans (hx_ab a (by omega) ha2)
    obtain ⟨zsb, zlc, zlf, zw, zenv⟩ := cursorPres_inputs B C ctx.rShadowBase ctx.rLc ctx.rLf
      ctx.rW ctx.hdis hsb hlc hlf hw henv hzp
    obtain ⟨y, tl', hy_ex, hdec, hy_inv⟩ := cursorAdvanceCode_execBounded ctx hk hx_lt hb zsb
      zlc zlf zw zenv hz_out ((hz_sc 7).trans hx_done) ((hz_sc 0).trans hx_t)
      ((hz_sc 1).trans hx_k) ((hz_sc 2).trans hx_x) ((hz_sc 3).trans hx_pk) hz_sl hp_z1 hp_z2
      hp_z3 hz_cur hz_zero_all
    exact ⟨y, tl', (ExecBounded.branch_neg (by
        simp only [Cond.Holds, hz_sl, hz_cc, show clearCur + 1 = 2 ^ (B.cMax * (k + 1)) by omega,
          Nat.lt_irrefl, not_false_eq_true]) hy_ex).mono (by omega),
      (by omega : clearCur = 2 ^ (B.cMax * (k + 1)) - 1) ▸ hdec, hy_inv⟩

private theorem cursorPhase2Code_execBounded {qTab r w L shadowBase Lc Lf ticksLeft : ℕ}
    {B : BankSpec qTab} {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf)
    {initMem : ℕ → ℕ} {x : Data r} (hx : ctx.inv initMem ticksLeft x)
    (hx_done : x.regs C.rDone = 0) (hx_ph : x.regs C.rPhase = 2) :
    ∃ y ticksLeft',
      ExecBounded w L (cursorPhase2Code B C ctx.rLc ctx.rLf) x y (3 * qTab + 28) ∧
      ticksLeft' + 1 ≤ ticksLeft ∧
      ctx.inv initMem ticksLeft' y := by
  dsimp only [CursorCtx.inv, CursorInv] at hx
  rcases hx with ⟨hb, hsb, hlc, hlf, hw, henv, hout, ⟨hd1, _⟩ | ⟨_, t, k, xVal, ph', _,
    clearCur, hx_t, hx_k, hx_x, hx_pk, hx_sl, hph', hx_cc, hk, hx_lt, rfl, hp1, hp2, hp3, hbody⟩⟩
  · omega
  obtain rfl : ph' = 2 := hph'.symm.trans hx_ph
  rcases hbody with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, hcc, hmem_cur, hx_pref, hx_ab⟩
  · exact absurd h0 (by decide)
  · exact absurd h1 (by decide)
  have hscr_le := (B.scrSlice_le_extraWords Lc Lf hk).2
  have hfit := ctx.hfit
  have hle := ctx.hle
  dsimp only [BankSpec.extraWords] at hscr_le hfit hle
  have hx_end := cursor_end_reg henv
  have hlt : Fits w (2 ^ (B.cMax * (k + 1))) := Nat.pow_lt_pow_right one_lt_two
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) (ctx.hcap t))
  have : C.rTmp0 ≠ C.rTmp1 := C.scalar_inj (by decide)
  let scrBase := shadowBase + B.tableWords Lc Lf
  let s1 := x.set C.rTmp0 (scrBase + clearCur)
  let s2 := s1.set C.rTmp1 0
  let s3 := s2.write (scrBase + clearCur) 0
  let z := (s3.set C.rTmp2 1).set C.rClearCur (clearCur + 1)
  have h01 : ExecBounded (B := .standard) w L
      (.op (.bin .add C.rTmp0 (C.env ⟨4 * qTab, by omega⟩) C.rClearCur)) x s1 1 :=
    ExecBounded.of_execWithin_regOnly trivial (WP.execWithin (by
      wram_exec [hx_end, hx_cc, hfit.of_le (by omega : scrBase + clearCur ≤ _)]
      exact rfl))
  have hstore : ExecBounded (B := .standard) w L (.op (.store C.rTmp0 C.rTmp1)) s2 s3 1 := by
    have h0 : s2.regs C.rTmp0 = scrBase + clearCur := by update_simp [s2, s1]
    have h1 : s2.regs C.rTmp1 = 0 := by update_simp [s2]
    dsimp only [s3]
    rw [← h0, ← h1]
    exact ExecBounded.store (by omega)
  have h05 : ExecBounded (B := .standard) w L
      (.op (.bin .add C.rClearCur C.rClearCur C.rTmp2)) (s3.set C.rTmp2 1) z 1 :=
    ExecBounded.of_execWithin_regOnly trivial (WP.execWithin (by
      have hs4_cc : (s3.set C.rTmp2 1).regs C.rClearCur = clearCur := by
        have h16 : C.rClearCur ≠ C.rTmp0 ∧ C.rClearCur ≠ C.rTmp1 ∧ C.rClearCur ≠ C.rTmp2 :=
          ⟨C.scalar_inj (by decide), C.scalar_inj (by decide), C.scalar_inj (by decide)⟩
        update_simp [s3, s2, s1] using hx_cc
      wram_exec [hs4_cc, (by update_simp : (s3.set C.rTmp2 1).regs C.rTmp2 = 1),
        hlt.of_le (by omega : clearCur + 1 ≤ _)]
      exact rfl))
  have hz_bd : z.Bounded w :=
    h05.bounded ((ExecBounded.const (B := .standard) (L := L)
      (fits_one (Nat.ne_of_gt ctx.hw1))).bounded
      (hstore.bounded ((ExecBounded.const (B := .standard) (L := L) (fits_zero w)).bounded
        (h01.bounded hb))))
  obtain ⟨y, tl', hy_br, hdec, hy_inv⟩ := cursorPhase2_post ctx hk hx_lt hcc hz_bd
    hsb hlc hlf hw henv hout hx_done hx_t hx_k hx_x hx_pk hx_sl hx_ph (by update_simp [z]) rfl
    (fun reg h8 h9 h10 h6 => by update_simp [z, s3, s2, s1]) hp1 hp2 hp3 hmem_cur hx_pref hx_ab
  dsimp only [cursorPhase2Code]
  exact ⟨y, tl', (h01.seq ((ExecBounded.const (fits_zero w)).seq (hstore.seq
    ((ExecBounded.const (fits_one (Nat.ne_of_gt ctx.hw1))).seq (h05.seq hy_br))))).mono
    (by omega), hdec, hy_inv⟩

private theorem cursorPhase1Aux_preserves {qTab r : ℕ} (B : BankSpec qTab) (C : CursorRegs B r)
    {reg : Fin r} (hr : ∀ i, C.emb i ≠ reg) :
    ∀ m (hm : m ≤ qTab), (cursorPhase1Aux B C m hm).Preserves reg
  | 0, _ => trivial
  | m + 1, hm => by
    have hsub : (cursorPhase1SubCode B C ⟨m, hm⟩).Preserves reg := by
      simp only [cursorPhase1SubCode, Code.Preserves, Op.dest, Op.bin, ne_eq, Option.some.injEq,
        reduceCtorEq, not_false_eq_true]
      exact ⟨hr _, hr _, Code.preserves_rename_of_forall_ne _ _ _ (fun _ => hr _), hr _,
        ⟨⟨hr _, hr _, trivial, hr _, hr _⟩, trivial⟩⟩
    simp only [cursorPhase1Aux, Code.Preserves, Op.dest, ne_eq, Option.some.injEq]
    exact ⟨hr _, ⟨hsub, cursorPhase1Aux_preserves B C hr m (by omega)⟩⟩

private theorem cursorTickCode_preserves {qTab r : ℕ} (B : BankSpec qTab) (C : CursorRegs B r)
    (rLc rLf : Fin r) {reg : Fin r} (hr : ∀ i, C.emb i ≠ reg) :
    (cursorTickCode B C rLc rLf).Preserves reg := by
  have hp0 : (cursorPhase0Code B C).Preserves reg := by
    simp only [cursorPhase0Code, Code.Preserves, Op.dest, Op.bin, ne_eq, Option.some.injEq,
      reduceCtorEq, not_false_eq_true]
    exact ⟨hr _, hr _, trivial, hr _, hr _, trivial, hr _,
      trivial, hr _, hr _, hr _, Code.preserves_rename_of_forall_ne _ _ _ (fun _ => hr _), hr _⟩
  have hcap : ∀ m hm, (cursorDispatchCapAux B C rLc rLf C.rTmp1 C.rTmp2
      (C.scr ⟨0, Nat.lt_trans Nat.zero_lt_one (buildScr_gt_one B)⟩)
      (C.scr ⟨1, buildScr_gt_one B⟩) m hm).Preserves reg := by
    intro m hm
    induction m with
    | zero => trivial
    | succ m ih =>
      have hb : (bankCapCode B ⟨m, hm⟩ C.rTmp1 rLc rLf
          (C.scr ⟨0, Nat.lt_trans Nat.zero_lt_one (buildScr_gt_one B)⟩)
          (C.scr ⟨1, buildScr_gt_one B⟩)).Preserves reg := by
        dsimp only [bankCapCode]
        split_ifs <;> simp only [Code.Preserves, Op.dest, Op.bin, ne_eq, Option.some.injEq] <;>
          first | exact hr _ | exact ⟨hr _, hr _, hr _, hr _⟩
      simp only [cursorDispatchCapAux, Code.Preserves, Op.dest, ne_eq, Option.some.injEq]
      exact ⟨hr _, ⟨hb, ih (by omega)⟩⟩
  have hp2 : (cursorPhase2Code B C rLc rLf).Preserves reg := by
    simp only [cursorPhase2Code, cursorAdvanceCode, Code.Preserves, Op.dest, Op.bin, ne_eq,
      Option.some.injEq, reduceCtorEq, not_false_eq_true]
    refine ⟨hr _, hr _, trivial, hr _, hr _, ⟨trivial, hr _, hr _, hr _, hr _, ⟨trivial, hr _,
      hcap qTab le_rfl, ⟨⟨hr _, hr _, hr _, hr _, hr _⟩,
      ⟨hr _, hr _, hr _, hr _, hr _, ⟨trivial, hr _⟩⟩⟩⟩⟩⟩
  simp only [cursorTickCode, cursorPhase1Code, Code.Preserves, Op.dest, ne_eq, Option.some.injEq]
  exact ⟨hr _, ⟨⟨hr _, ⟨hp0, ⟨hr _, ⟨cursorPhase1Aux_preserves B C hr qTab le_rfl, hp2⟩⟩⟩⟩,
    trivial⟩⟩

private theorem cursorInv_set {qTab r : ℕ} {B : BankSpec qTab} {C : CursorRegs B r}
    {rShadowBase rLc rLf rW : Fin r} {L : CursorLayout} {initMem : ℕ → ℕ} {ticksLeft : ℕ}
    {reg : Fin r} (hr_in : reg ≠ rShadowBase ∧ reg ≠ rLc ∧ reg ≠ rLf ∧ reg ≠ rW)
    (hr_env : ∀ u, C.env u ≠ reg) (hr_sc : ∀ j : Fin 11, j.val < 8 → C.scalar j ≠ reg)
    (hr_scr : ∀ k, C.scr k ≠ reg) {v : ℕ} (hv : Fits L.wordWidth v) {x : Data r}
    (hx : CursorInv B C rShadowBase rLc rLf rW L initMem ticksLeft x) :
    CursorInv B C rShadowBase rLc rLf rW L initMem ticksLeft (x.set reg v) := by
  have hkeep {a : Fin r} (ha : a ≠ reg) : (x.set reg v).regs a = x.regs a := by update_simp
  rcases hr_in with ⟨h_sb, h_lc, h_lf, h_w⟩
  rcases hx with ⟨hb, hsb, hlc, hlf, hw, henv, hout, hst⟩
  refine ⟨hb.set hv, (hkeep h_sb.symm).trans hsb, (hkeep h_lc.symm).trans hlc,
    (hkeep h_lf.symm).trans hlf, (hkeep h_w.symm).trans hw,
    funext fun u => (hkeep (hr_env u)).trans (congrFun henv u), hout, ?_⟩
  rcases hst with ⟨hd1, h⟩ | ⟨hd0, t, k, xv, ph, rem, cc, ht, hk, hx, hpk, hsl, hph, hcc, hk',
      hx', htl, hp1, hp2, hp3, hbody⟩
  · exact Or.inl ⟨(hkeep (hr_sc 7 (by decide))).trans hd1, h⟩
  · refine Or.inr ⟨(hkeep (hr_sc 7 (by decide))).trans hd0, t, k, xv, ph, rem, cc,
      (hkeep (hr_sc 0 (by decide))).trans ht, (hkeep (hr_sc 1 (by decide))).trans hk,
      (hkeep (hr_sc 2 (by decide))).trans hx, (hkeep (hr_sc 3 (by decide))).trans hpk,
      (hkeep (hr_sc 4 (by decide))).trans hsl, (hkeep (hr_sc 5 (by decide))).trans hph,
      (hkeep (hr_sc 6 (by decide))).trans hcc, hk', hx', htl, hp1, hp2, hp3, ?_⟩
    rcases hbody with h0 | ⟨rfl, ev, pc, hev, hpc, hrem, hrpc, hsc_len, hev_r, hev_m, hab, fs,
        hruns, hhalt⟩ | h2
    · exact Or.inl h0
    · exact Or.inr (Or.inl ⟨rfl, ev, pc, hev, hpc, hrem, (hkeep (hr_scr _)).trans hrpc,
        (hkeep (hr_scr _)).trans hsc_len, fun j => (hkeep (hr_scr _)).trans (hev_r j), hev_m, hab,
        fs, hruns, hhalt⟩)
    · exact Or.inr (Or.inr h2)

private theorem cursorTick_branch_exec {qTab r w L shadowBase Lc Lf ph bd tl tl' : ℕ}
    {B : BankSpec qTab} {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf)
    {initMem : ℕ → ℕ} {x y : Data r} (hd0 : x.regs C.rDone = 0) (hph : x.regs C.rPhase = ph)
    {c : Code .standard r} (hbd : bd ≤ B.tickCost - 8)
    (hc : ExecBounded w L c (if ph = 0 then x.set C.rTmp0 0 else x.set C.rTmp0 1) y bd)
    (hceq : if ph = 0 then c = cursorPhase0Code B C else
      if ph = 1 then c = cursorPhase1Code B C else c = cursorPhase2Code B C ctx.rLc ctx.rLf)
    (hdec : tl' + 1 ≤ tl) (hy : ctx.inv initMem tl' y) :
    ∃ y tl', ExecBounded w L (cursorTickCode B C ctx.rLc ctx.rLf) x y B.tickCost ∧
      (if x.regs C.rDone = 1 then tl' = 0 else tl' + 1 ≤ tl) ∧
      ctx.inv initMem tl' y ∧ ∀ reg, (∀ i, C.emb i ≠ reg) → y.regs reg = x.regs reg := by
  have hf1 : Fits w 1 := fits_one (Nat.ne_of_gt ctx.hw1)
  have hcond_d : (Cond.lt C.rDone C.rTmp0).Holds (x.set C.rTmp0 1) := by
    have : C.rDone ≠ C.rTmp0 := C.scalar_inj (by decide)
    simp only [Cond.Holds, show (x.set C.rTmp0 1).regs C.rDone = 0 from by update_simp using hd0,
      show (x.set C.rTmp0 1).regs C.rTmp0 = 1 from by update_simp, Nat.zero_lt_one]
  have hph_set (s : Data r) (hs : s.regs C.rPhase = ph) (v : ℕ) :
      (s.set C.rTmp0 v).regs C.rPhase = ph := by
    have : C.rPhase ≠ C.rTmp0 := C.scalar_inj (by decide)
    update_simp using hs
  have hph0 : ((x.set C.rTmp0 1).set C.rTmp0 0).regs C.rPhase = ph := hph_set _ (hph_set x hph 1) 0
  have hph1 : (((x.set C.rTmp0 1).set C.rTmp0 0).set C.rTmp0 1).regs C.rPhase = ph :=
    hph_set _ hph0 1
  have htc : 8 ≤ B.tickCost := by
    dsimp only [BankSpec.tickCost]
    omega
  have hex : ExecBounded w L (cursorTickCode B C ctx.rLc ctx.rLf) x y B.tickCost := by
    dsimp only [cursorTickCode]
    refine ((ExecBounded.const (B := .standard) hf1).seq <| .branch_pos hcond_d <|
      (ExecBounded.const (B := .standard) (fits_zero w)).seq (T₂ := bd + 5) ?_).mono (by omega)
    by_cases hp0 : ph = 0
    · simp only [hp0, ↓reduceIte] at hc hceq
      subst hceq
      refine (ExecBounded.branch_pos ?_ (Data.set_set x C.rTmp0 1 0 ▸ hc)).mono (by omega)
      simp only [Cond.Holds, hph0, Data.set_regs, Function.update_self, hp0]
    · simp only [hp0, ↓reduceIte] at hc hceq
      have hc0 : ¬(Cond.eq C.rPhase C.rTmp0).Holds ((x.set C.rTmp0 1).set C.rTmp0 0) := by
        simp only [Cond.Holds, hph0, Data.set_regs, Function.update_self]
        omega
      have hc' : ExecBounded w L c (((x.set C.rTmp0 1).set C.rTmp0 0).set C.rTmp0 1) y bd := by
        rw [Data.set_set, Data.set_set]
        exact hc
      refine (ExecBounded.branch_neg hc0 <| (ExecBounded.const (B := .standard) hf1).seq
        (T₂ := bd + 2) ?_).mono (by omega)
      split_ifs at hceq with hp1
      · subst hceq
        refine (ExecBounded.branch_pos ?_ hc').mono (by omega)
        simp only [Cond.Holds, hph1, Data.set_regs, Function.update_self, hp1]
      · subst hceq
        refine ExecBounded.branch_neg ?_ hc'
        simp only [Cond.Holds, hph1, Data.set_regs, Function.update_self]
        exact hp1
  exact ⟨_, _, hex, by simp only [hd0, Nat.zero_ne_one, ↓reduceIte, hdec], hy,
    fun _ hr => hex.regs_eq (cursorTickCode_preserves B C ctx.rLc ctx.rLf hr)⟩

/-- Execute a single worst-case `O(1)` tick (`≤ B.tickCost` instructions, independent of `Lc`,
`Lf`, and `w`), preserving `CursorInv`, framing outside `[shadowBase, shadowBase + extraWords)`,
and strictly decrementing `ticksLeft` whenever `done = 0`. -/
theorem cursorTickCode_execBounded {qTab r w L shadowBase Lc Lf ticksLeft : ℕ}
    (B : BankSpec qTab) (C : CursorRegs B r) (rShadowBase rLc rLf rW : Fin r)
    (hw0 : B.w₀ ≤ w) (hle : shadowBase + B.extraWords Lc Lf ≤ L)
    (hfit : Fits w (shadowBase + B.extraWords Lc Lf))
    (hprog : ∀ s, (B.prog s).length ≤ 2 ^ w)
    (hdis : C.DisjointInputs rShadowBase rLc rLf rW) {initMem : ℕ → ℕ} {x : Data r}
    (hx : CursorInv B C rShadowBase rLc rLf rW ⟨shadowBase, w, Lc, Lf⟩ initMem ticksLeft x) :
    ∃ y ticksLeft',
      ExecBounded w L (cursorTickCode B C rLc rLf) x y B.tickCost ∧
      (if x.regs C.rDone = 1 then ticksLeft' = 0 else ticksLeft' + 1 ≤ ticksLeft) ∧
      CursorInv B C rShadowBase rLc rLf rW ⟨shadowBase, w, Lc, Lf⟩ initMem ticksLeft' y ∧
      ∀ reg, (∀ i, C.emb i ≠ reg) → y.regs reg = x.regs reg := by
  let ctx : CursorCtx B C w L shadowBase Lc Lf :=
    ⟨rShadowBase, rLc, rLf, rW, hw0, hle, hfit, hprog, hdis⟩
  have hf1 : Fits w 1 := fits_one (Nat.ne_of_gt ctx.hw1)
  let x1 := x.set C.rTmp0 1
  let set0 {v : ℕ} (hv : Fits w v) :=
    cursorInv_set (C.scalar_disjoint hdis 8) (fun u => (C.scalar_ne_env 8 u).symm)
      (fun j hj => C.scalar_inj (by omega)) (fun k => (C.scalar_ne_scr 8 k).symm) hv hx
  have ⟨_, _, _, _, _, _, _, hstate⟩ := id hx
  rcases hstate with ⟨hd1, rfl, _⟩ |
      ⟨hd0, t, _, _, _, _, _, ht, _, _, _, _, hph, _, _, _, _, _, _, _, hbody⟩
  · have hcond : ¬(Cond.lt C.rDone C.rTmp0).Holds x1 := by
      have : C.rDone ≠ C.rTmp0 := C.scalar_inj (by decide)
      simp only [Cond.Holds, show x1.regs C.rDone = 1 from by update_simp [x1] using hd1,
        show x1.regs C.rTmp0 = 1 from by update_simp [x1], Nat.lt_irrefl, not_false_eq_true]
    have hex : ExecBounded w L (cursorTickCode B C ctx.rLc ctx.rLf) x x1 B.tickCost :=
      ((.const hf1 : ExecBounded w L _ x x1 1).seq (.branch_neg hcond
        ExecBoundedExact.skip.within)).mono (by
          dsimp only [BankSpec.tickCost]
          omega)
    exact ⟨x1, 0, hex, by simp only [hd1, ↓reduceIte], set0 hf1, fun _ hreg =>
      hex.regs_eq (cursorTickCode_preserves B C rLc rLf hreg)⟩
  · have hs_reg {v} (j : Fin 11) (hj : j ≠ 8 := by decide) :
        (x.set C.rTmp0 v).regs (C.scalar j) = x.regs (C.scalar j) := by
      have : C.scalar j ≠ C.rTmp0 := C.scalar_inj hj
      update_simp
    have := Finset.le_sup (f := fun s : Fin qTab => (B.prog s).length) (Finset.mem_univ t)
    rcases hbody with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · obtain ⟨y, tl', hy_ex, hdec, hy_inv⟩ := cursorPhase0Code_execBounded ctx
        (set0 (fits_zero w)) ((hs_reg 7).trans hd0) ((hs_reg 5).trans hph)
      exact cursorTick_branch_exec ctx hd0 hph (bd := B.buildScr + 12) (by
        dsimp only [BankSpec.tickCost]
        omega) hy_ex rfl hdec hy_inv
    · obtain ⟨y, tl', hy_ex, hdec, hy_inv⟩ := cursorPhase1Aux_execBounded ctx qTab le_rfl
        t.isLt (set0 hf1) ((hs_reg 7).trans hd0) ((hs_reg 5).trans hph) ((hs_reg 0).trans ht)
      exact cursorTick_branch_exec ctx hd0 hph (bd := 6 * (B.prog t).length + 3 * qTab + 31) (by
        dsimp only [BankSpec.tickCost]
        omega) hy_ex rfl hdec hy_inv
    · obtain ⟨y, tl', hy_ex, hdec, hy_inv⟩ := cursorPhase2Code_execBounded ctx
        (set0 hf1) ((hs_reg 7).trans hd0) ((hs_reg 5).trans hph)
      exact cursorTick_branch_exec ctx hd0 hph (bd := 3 * qTab + 28) (by
        dsimp only [BankSpec.tickCost]
        omega) hy_ex rfl hdec hy_inv

private theorem cursorStepK_loop {qTab r w L shadowBase Lc Lf b : ℕ}
    {B : BankSpec qTab} {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf)
    (rSteps rIter rOne : Fin r) (hsi : rSteps ≠ rIter) (hio : rIter ≠ rOne)
    (hb_fit : Fits w b)
    (haux_in : ∀ reg ∈ [rIter, rOne],
      reg ≠ ctx.rShadowBase ∧ reg ≠ ctx.rLc ∧ reg ≠ ctx.rLf ∧ reg ≠ ctx.rW)
    (haux_emb : ∀ reg ∈ [rSteps, rIter, rOne], ∀ i, C.emb i ≠ reg) {initMem : ℕ → ℕ} :
    ∀ m (k : ℕ), k + m = b → ∀ {z : Data r} {tl : ℕ},
      z.regs rSteps = b → z.regs rIter = k → z.regs rOne = 1 →
      ctx.inv initMem tl z →
      ∃ y tl',
        ExecBounded w L (.loop (.lt rIter rSteps)
          (.seq (cursorTickCode B C ctx.rLc ctx.rLf) (.op (.bin .add rIter rIter rOne)))) z y
          (m * (B.tickCost + 3) + 2) ∧ tl' ≤ tl - m ∧
        ctx.inv initMem tl' y ∧
        ∀ reg, (∀ i, C.emb i ≠ reg) → reg ≠ rIter → reg ≠ rOne → y.regs reg = z.regs reg
  | 0, k, hk, z, tl, hzs, hzi, _, hz => by
    refine ⟨z, tl, ?_, by omega, hz, fun _ _ _ _ => rfl⟩
    refine (ExecBoundedExact.loop_exit ?_).within.mono (by omega)
    simp only [Cond.Holds, hzs, hzi]
    omega
  | m + 1, k, hk, z, tl, hzs, hzi, hzo, hz => by
    obtain ⟨z1, tl1, hz1_ex, hdec, hz1, hz1_pres⟩ := cursorTickCode_execBounded B C ctx.rShadowBase
      ctx.rLc ctx.rLf ctx.rW ctx.hw0 ctx.hle ctx.hfit ctx.hprog ctx.hdis hz
    have hz1_s : z1.regs rSteps = b :=
      (hz1_pres _ (haux_emb rSteps (by simp only [List.mem_cons, true_or]))).trans hzs
    have hz1_i : z1.regs rIter = k :=
      (hz1_pres _ (haux_emb rIter (by simp only [List.mem_cons, true_or, or_true]))).trans hzi
    have hz1_o : z1.regs rOne = 1 :=
      (hz1_pres _ (haux_emb rOne (by simp only [List.mem_cons, true_or, or_true]))).trans hzo
    have hk1 : Fits w (k + 1) := by fits
    have hz2_ex : ExecBounded (B := .standard) w L (.op (.bin .add rIter rIter rOne)) z1
        (z1.set rIter (k + 1)) 1 :=
      ExecBounded.of_execWithin_regOnly trivial (WP.execWithin (by
        wram_exec [hz1_i, hz1_o, hk1]
        exact rfl))
    have hio' := hio.symm
    have hri_emb : ∀ i, C.emb i ≠ rIter :=
      haux_emb rIter (by simp only [List.mem_cons, true_or, or_true])
    obtain ⟨y, tl', hy_ex, htle, hy_inv, hy_pres⟩ := cursorStepK_loop ctx rSteps rIter rOne hsi
      hio hb_fit haux_in haux_emb m (k + 1) (by omega) (z := z1.set rIter (k + 1))
      (by update_simp using hz1_s) (by update_simp) (by update_simp using hz1_o)
      (cursorInv_set (haux_in rIter (by simp only [List.mem_cons, true_or]))
        (fun _ => hri_emb _) (fun _ _ => hri_emb _) (fun _ => hri_emb _) hk1 hz1)
    have htl1 : tl1 ≤ tl - 1 := by split_ifs at hdec <;> omega
    refine ⟨y, tl', (ExecBounded.loop_iter (by
        simp only [Cond.Holds, hzs, hzi]
        omega) (hz1_ex.seq hz2_ex) hy_ex).mono (by
        rw [Nat.succ_mul]
        omega), htle.trans (by omega),
      hy_inv, fun reg hr hri hro => ?_⟩
    rw [hy_pres reg hr hri hro]
    update_simp using hz1_pres reg hr

/-- Execute `cursorStepKCode` for `b` ticks in `O(b)` worst-case instructions
(`b * (B.tickCost + 3) + 6`), leaving at most `ticksLeft - b` remaining ticks while framing
outside `[shadowBase, shadowBase + extraWords)`. -/
theorem cursorStepKCode_execBounded {qTab r w L shadowBase Lc Lf b ticksLeft : ℕ}
    (B : BankSpec qTab) (C : CursorRegs B r) (rShadowBase rLc rLf rW rSteps rIter rOne : Fin r)
    (hw0 : B.w₀ ≤ w) (hle : shadowBase + B.extraWords Lc Lf ≤ L)
    (hfit : Fits w (shadowBase + B.extraWords Lc Lf))
    (hprog : ∀ s, (B.prog s).length ≤ 2 ^ w)
    (hdis : C.DisjointInputs rShadowBase rLc rLf rW)
    (hnodup : [rSteps, rIter, rOne].Nodup)
    (haux_in : ∀ reg ∈ [rIter, rOne],
      reg ≠ rShadowBase ∧ reg ≠ rLc ∧ reg ≠ rLf ∧ reg ≠ rW)
    (haux_emb : ∀ reg ∈ [rSteps, rIter, rOne], ∀ i, C.emb i ≠ reg)
    {initMem : ℕ → ℕ} {x : Data r} (hx_steps : x.regs rSteps = b)
    (hx : CursorInv B C rShadowBase rLc rLf rW ⟨shadowBase, w, Lc, Lf⟩ initMem ticksLeft x) :
    ∃ y ticksLeft',
      ExecBounded w L (cursorStepKCode B C rLc rLf rSteps rIter rOne) x y
        (b * (B.tickCost + 3) + 6) ∧
      ticksLeft' ≤ ticksLeft - b ∧
      CursorInv B C rShadowBase rLc rLf rW ⟨shadowBase, w, Lc, Lf⟩ initMem ticksLeft' y ∧
      ∀ reg, (∀ i, C.emb i ≠ reg) → reg ≠ rIter → reg ≠ rOne → y.regs reg = x.regs reg := by
  let ctx : CursorCtx B C w L shadowBase Lc Lf :=
    ⟨rShadowBase, rLc, rLf, rW, hw0, hle, hfit, hprog, hdis⟩
  have hf1 : Fits w 1 := fits_one (Nat.ne_of_gt ctx.hw1)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq,
    List.nodup_nil, and_true] at hnodup
  obtain ⟨⟨hsi, hso⟩, hio, -⟩ := hnodup
  obtain ⟨⟨hxb, _⟩, -⟩ := id hx
  have hb_fit : Fits w b := hx_steps ▸ hxb rSteps
  let x1 := (x.set rIter 0).set rOne 1
  have hri_emb : ∀ i, C.emb i ≠ rIter :=
    haux_emb rIter (by simp only [List.mem_cons, true_or, or_true])
  have hro_emb : ∀ i, C.emb i ≠ rOne :=
    haux_emb rOne (by simp only [List.mem_cons, true_or, or_true])
  have hx1_inv := cursorInv_set (haux_in rOne (by simp only [List.mem_cons, true_or, or_true]))
    (fun _ => hro_emb _) (fun _ _ => hro_emb _) (fun _ => hro_emb _) hf1
    (cursorInv_set (haux_in rIter (by simp only [List.mem_cons, true_or]))
      (fun _ => hri_emb _) (fun _ _ => hri_emb _) (fun _ => hri_emb _) (fits_zero w) hx)
  obtain ⟨y, tl', hy_ex, htle, hy_inv, hy_pres⟩ := cursorStepK_loop ctx rSteps rIter rOne hsi hio
    hb_fit haux_in haux_emb b 0 (Nat.zero_add b) (z := x1)
    (by update_simp [x1] using hx_steps) (by update_simp [x1]) (by update_simp [x1]) hx1_inv
  refine ⟨y, tl',
    ((ExecBounded.const (B := .standard) (fits_zero w)).seq
      ((ExecBounded.const (B := .standard) hf1).seq hy_ex)).mono (by omega),
    htle, hy_inv, fun reg hr hri hro => ?_⟩
  rw [hy_pres reg hr hri hro]
  update_simp [x1]

/-- Running `cursorStepKCode` for `b` ticks with `ticksLeft ≤ b` completes the shadow bank in
`b * (B.tickCost + 3) + 6` instructions, establishing `(B.bank shadowBase w Lc Lf).Rep y.mem`,
`done = 1`, and zeroed scratch `[scrBase, scrBase + scrWords)`. -/
theorem cursorTicks_complete {qTab r w L shadowBase Lc Lf b ticksLeft : ℕ}
    (B : BankSpec qTab) (C : CursorRegs B r) (rShadowBase rLc rLf rW rSteps rIter rOne : Fin r)
    (hw0 : B.w₀ ≤ w) (hle : shadowBase + B.extraWords Lc Lf ≤ L)
    (hfit : Fits w (shadowBase + B.extraWords Lc Lf))
    (hprog : ∀ s, (B.prog s).length ≤ 2 ^ w)
    (hdis : C.DisjointInputs rShadowBase rLc rLf rW)
    (hnodup : [rSteps, rIter, rOne].Nodup)
    (haux_in : ∀ reg ∈ [rIter, rOne],
      reg ≠ rShadowBase ∧ reg ≠ rLc ∧ reg ≠ rLf ∧ reg ≠ rW)
    (haux_emb : ∀ reg ∈ [rSteps, rIter, rOne], ∀ i, C.emb i ≠ reg)
    {initMem : ℕ → ℕ} {x : Data r} (hx_steps : x.regs rSteps = b) (hb : ticksLeft ≤ b)
    (hx : CursorInv B C rShadowBase rLc rLf rW ⟨shadowBase, w, Lc, Lf⟩ initMem ticksLeft x) :
    ∃ y,
      ExecBounded w L (cursorStepKCode B C rLc rLf rSteps rIter rOne) x y
        (b * (B.tickCost + 3) + 6) ∧
      (B.bank shadowBase w Lc Lf).Rep y.mem ∧ y.regs C.rDone = 1 ∧
      (∀ a, shadowBase + B.tableWords Lc Lf ≤ a → a < shadowBase + B.extraWords Lc Lf →
        y.mem a = 0) ∧
      (∀ a, a < shadowBase ∨ shadowBase + B.extraWords Lc Lf ≤ a → y.mem a = initMem a) ∧
      CursorInv B C rShadowBase rLc rLf rW ⟨shadowBase, w, Lc, Lf⟩ initMem 0 y ∧
      ∀ reg, (∀ i, C.emb i ≠ reg) → reg ≠ rIter → reg ≠ rOne → y.regs reg = x.regs reg := by
  obtain ⟨y, ticksLeft', hy_ex, htle, hy_inv, hy_pres⟩ := cursorStepKCode_execBounded B C
    rShadowBase rLc rLf rW rSteps rIter rOne hw0 hle hfit hprog hdis hnodup haux_in haux_emb
    hx_steps hx
  have ht0 : ticksLeft' = 0 := by omega
  subst ht0
  rcases hy_inv with ⟨hyb, hysb, hylc, hylf, hyw, hyenv, hyout,
      ⟨hd1, _, hrep, hzero⟩ | ⟨_, t, k, xv, ph, rem, cc, _, _, _, _, _, _, _, _, _, htick0, _, _, _,
        hbody⟩⟩
  · exact ⟨y, hy_ex, hrep, hd1, hzero, hyout, ⟨hyb, hysb, hylc, hylf, hyw, hyenv, hyout,
      Or.inl ⟨hd1, rfl, hrep, hzero⟩⟩, hy_pres⟩
  · exfalso
    dsimp only [cursorTicksLeft] at htick0
    simp only [Nat.not_le_of_gt t.isLt, ↓reduceDIte] at htick0
    split_ifs at htick0 with h0 h1
    · omega
    · omega
    · have hcc_lt : cc < 2 ^ (B.cMax * (k + 1)) := by
        rcases hbody with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, hcc_lt, _⟩
        · exact absurd rfl h0
        · exact absurd rfl h1
        · exact hcc_lt
      omega

/-! ## §6. Dual-Bank Slot (`DualBankSlot`) -/

/-- Dual-bank descriptor pairing an `active` table bank with an incremental `shadow` bank under
construction. -/
structure DualBankSlot {qTab : ℕ} (B : BankSpec qTab) where
  /-- Base address of the currently active bank. -/
  activeBase : ℕ
  /-- Word width `w`. -/
  wordWidth : ℕ
  /-- Active compatibility capacity `Lc`. -/
  activeLc : ℕ
  /-- Active friendly capacity `Lf`. -/
  activeLf : ℕ
  /-- Base address of the shadow bank. -/
  shadowBase : ℕ
  /-- Shadow compatibility capacity `Lc'`. -/
  shadowLc : ℕ
  /-- Shadow friendly capacity `Lf'`. -/
  shadowLf : ℕ

namespace DualBankSlot

variable {qTab : ℕ} {B : BankSpec qTab} (S : DualBankSlot B)

/-- Physical `TableBank` corresponding to the active slot. -/
@[expose] def activeBank : TableBank StorageBackend.wordAligned qTab :=
  B.bank S.activeBase S.wordWidth S.activeLc S.activeLf

/-- Physical `TableBank` corresponding to the shadow slot. -/
@[expose] def shadowBank : TableBank StorageBackend.wordAligned qTab :=
  B.bank S.shadowBase S.wordWidth S.shadowLc S.shadowLf

/-- Disjointness of the active bank `[activeBase, activeBase + tableWords)` from the shadow build
workspace `[shadowBase, shadowBase + extraWords)`. -/
@[expose] def DisjointRegions : Prop :=
  S.activeBase + B.tableWords S.activeLc S.activeLf ≤ S.shadowBase ∨
    S.shadowBase + B.extraWords S.shadowLc S.shadowLf ≤ S.activeBase

/-- Any `cursorTickCode` step preserves `S.activeBank.Rep` whenever the active and shadow regions
are disjoint. -/
theorem activeRep_of_shadowUpdate (hdis : S.DisjointRegions)
    {m₁ m₂ : ℕ → ℕ} (hact : S.activeBank.Rep m₁)
    (hframe : ∀ a, a < S.shadowBase ∨ S.shadowBase + B.extraWords S.shadowLc S.shadowLf ≤ a →
      m₂ a = m₁ a) :
    S.activeBank.Rep m₂ :=
  bank_rep_preserves_outside hact fun _ _ _ =>
    hframe _ (hdis.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))

end DualBankSlot

end Cslib.DataStructure.WordRAM.FourRussians
