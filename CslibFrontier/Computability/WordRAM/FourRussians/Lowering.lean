/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.FourRussians.Compile
import CslibFrontier.Computability.WordRAM.BoundedAllocation
import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.UpdateSimp

/-!
# Mixed Op Families, Friendly Compatibility, and Mixed-Op Lowering

Defines `MixedOpFamily` (`MixedOpFamily.toBasis`) and `MixedLowering`, and proves
`LookupTableFriendly.toLookupTableCompatible` and `MixedOpFamily.exists_lowering` (plus its
width-1 specialization `MixedOpFamily.exists_lowering_widthOne` using `FullWordFriendly`),
compiling mixed compatible and friendly bit operations into bounded lookup tables over a
`StorageBackend` and width-independent compiled emitters.

## Main definitions

* `Cslib.WordRAM.FourRussians.MixedOpFamily`,
  `Cslib.WordRAM.FourRussians.MixedOpFamily.toBasis`: mixed compatible/friendly `BitOp` families.
* `Cslib.WordRAM.FourRussians.MixedLowering`: bundled table specification and emitter output of
  mixed-op lowering.

## Main results

* `Cslib.WordRAM.FourRussians.LookupTableFriendly.toLookupTableCompatible`: reduces every
  friendly bit operation to a compatible one.
* `Cslib.WordRAM.FourRussians.MixedOpFamily.exists_lowering`,
  `Cslib.WordRAM.FourRussians.MixedOpFamily.exists_lowering_widthOne`,
  `Cslib.WordRAM.FourRussians.MixedOpFamily.exists_lowering_wordAligned`,
  `Cslib.WordRAM.FourRussians.MixedOpFamily.exists_lowering_widthOne_wordAligned`: lowers mixed op
  families to table lookups plus width-independent code, with store-free emitted code over
  `StorageBackend.wordAligned`.
* `Cslib.WordRAM.FourRussians.two_pow_logWidth_rpow_le`,
  `Cslib.WordRAM.FourRussians.bound_of_logWidth`: subpolynomial table-size and
  build-time bounds under `L ≤ logWidth Cw M`.
-/

public section

namespace Cslib.WordRAM.FourRussians

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure

attribute [local grind =] Data.set_regs_of_eq Data.set_regs_of_ne

private def clearMappedCode {N : ℕ} : {m : ℕ} → (Fin m → Fin N) → Code .standard N
  | 0, _ => .skip
  | m + 1, f =>
    .seq (clearMappedCode (fun j : Fin m => f j.castSucc)) (.op (.const (f (Fin.last m)) 0))

private theorem clearMappedCode_not_readsWidth {N : ℕ} :
    ∀ {m : ℕ} (f : Fin m → Fin N), ¬(clearMappedCode f).ReadsWidth
  | 0, _ => id
  | _ + 1, _ => not_or.mpr ⟨clearMappedCode_not_readsWidth _, id⟩

private theorem clearMappedCode_storeFree {N : ℕ} :
    ∀ {m : ℕ} (f : Fin m → Fin N), (clearMappedCode f).StoreFree
  | 0, _ => trivial
  | _ + 1, _ => ⟨clearMappedCode_storeFree _, trivial⟩

private theorem clearMappedCode_execBounded {N w L : ℕ} :
    ∀ {m : ℕ} (f : Fin m → Fin N) (d : Data N),
      ∃ y, ExecBounded w L (clearMappedCode f) d y m ∧ y.mem = d.mem ∧
        (∀ j : Fin m, y.regs (f j) = 0) ∧
        (∀ reg : Fin N, (∀ j : Fin m, f j ≠ reg) → y.regs reg = d.regs reg)
  | 0, _, d => ⟨d, ExecBoundedExact.skip.within, rfl, fun j => j.elim0, fun _ _ => rfl⟩
  | m + 1, f, d => by
    obtain ⟨y₁, hy₁, hm₁, h0, hpres⟩ :=
      clearMappedCode_execBounded (fun j : Fin m => f j.castSucc) d
    refine ⟨y₁.set (f (Fin.last m)) 0, hy₁.seq (.const (fits_zero w)), hm₁,
      Fin.lastCases (by simp [Data.set]) fun k => by
        by_cases hfl : f k.castSucc = f (Fin.last m) <;> simp [Data.set, hfl, h0 k],
      fun reg hne => by simp [Data.set, Function.update_of_ne (hne (Fin.last m)).symm,
        hpres reg fun k => hne k.castSucc]⟩

private theorem isRegOnlyCode_allOps {B : Basis} {r : ℕ} {c : Code B r} (h : IsRegOnlyCode c) :
    Code.AllOps IsRegOnlyOp c := by
  induction c with
  | skip => trivial
  | rand => exact h.elim
  | op => exact h
  | seq _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | branch _ _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | loop _ _ ih | loopUntil _ _ ih => exact ih h

private theorem isRegOnlyOp_mem_eq {B : Basis} {r w : ℕ} {o : Op B r} {z u : Data r}
    (ho : IsRegOnlyOp o) (heo : o.eval w z = some u) : u.mem = z.mem :=
  funext fun a => Op.eval_modifies heo a (by
    cases o <;> simp_all [IsRegOnlyOp, Op.probes, Probe.writes])

private def clearMemAndRegsCode {N : ℕ} (rLim rIdx rZero rOne rTwo : Fin N) :
    Code .standard N :=
  .seq (.op (.const rTwo 0))
    (.seq (zeroFillSliceCode rTwo rLim rIdx rZero rOne)
      (clearMappedCode ![rIdx, rZero, rOne, rTwo]))

private theorem clearMemAndRegsCode_not_readsWidth {N : ℕ}
    (rLim rIdx rZero rOne rTwo : Fin N) :
    ¬(clearMemAndRegsCode rLim rIdx rZero rOne rTwo).ReadsWidth :=
  not_or.mpr ⟨id, not_or.mpr ⟨zeroFillSliceCode_not_readsWidth _ _ _ _ _,
    clearMappedCode_not_readsWidth _⟩⟩

private theorem clearMemAndRegsCode_execBounded {N w lim : ℕ}
    (rLim rIdx rZero rOne rTwo : Fin N) (hnd : [rLim, rIdx, rZero, rOne, rTwo].Nodup)
    (hw : 1 ≤ w) (d : Data N) (hrlim : d.regs rLim = lim) (hfit : Fits w lim)
    (hzero : ∀ a, lim ≤ a → d.mem a = 0) :
    ∃ y, ExecBounded w lim (clearMemAndRegsCode rLim rIdx rZero rOne rTwo) d y (6 * lim + 10) ∧
      y.mem = (fun _ => 0) ∧
      (y.regs rIdx = 0 ∧ y.regs rZero = 0 ∧ y.regs rOne = 0 ∧ y.regs rTwo = 0) ∧
      ∀ reg, reg ≠ rIdx → reg ≠ rZero → reg ≠ rOne → reg ≠ rTwo → y.regs reg = d.regs reg := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34, -⟩ := hnd
  have hdb : [rTwo, rIdx, rZero, rOne].Nodup := by
    simp [h14, h24, h34, h12, h13, h23, eq_comm]
  have hdl : [rLim, rIdx, rZero, rOne].Nodup := by simp [h01, h02, h03, h12, h13, h23]
  have h1 : ExecBounded (B := .standard) w lim (.op (.const rTwo 0)) d (d.set rTwo 0) 1 :=
    ExecBounded.const (fits_zero w)
  have hlim2 : (d.set rTwo 0).regs rLim = lim := by wram_simp [hrlim, h04]
  have hr2 : (d.set rTwo 0).regs rTwo = 0 := by wram_simp
  obtain ⟨y₁, hy₁, hm1_out, hm1_zero, _, hy1_lim, _, hpres1⟩ :=
    zeroFillSliceCode_execBounded (L := lim) rTwo rLim rIdx rZero rOne hw hdb hdl
      (hlim2 ▸ hfit) (by
        rw [hr2, hlim2, zero_add]
        exact hfit.le)
      (by rw [hr2, hlim2, zero_add])
  rw [hlim2] at hy₁
  rw [hr2, hlim2, zero_add] at hm1_out hm1_zero
  obtain ⟨y₂, hy₂, hm_eq, h0, hpres2⟩ :=
    clearMappedCode_execBounded (L := lim) ![rIdx, rZero, rOne, rTwo] y₁
  refine ⟨y₂, (h1.seq (hy₁.seq hy₂)).mono (by omega), funext fun a => by
      rw [hm_eq]
      by_cases ha : a < lim
      · exact hm1_zero a (Nat.zero_le a) ha
      · exact (hm1_out a (Or.inr (Nat.not_lt.mp ha))).trans (hzero a (Nat.not_lt.mp ha)),
    ⟨h0 0, h0 1, h0 2, h0 3⟩, fun reg h1' h2' h3' h4' => by
      rw [hpres2 reg fun j => by fin_cases j <;> simp [Ne.symm, *]]
      by_cases hreg_lim : reg = rLim
      · subst hreg_lim
        exact hy1_lim.trans (Data.set_regs_of_ne h04 0)
      · rw [hpres1 reg h4' hreg_lim h1' h2' h3', Data.set_regs_of_ne h4']⟩

private theorem init_pair_mem_ge {r a b addr : ℕ} (h : 4 ≤ addr) :
    (Data.init (r := r) [a, b]).mem addr = 0 := by
  rcases addr with _ | _ | _ | _ | _ <;> simp_all [Data.init]

private theorem execBounded_load_lt {r w L : ℕ} {d a : Fin r} {x : Data r} {v : ℕ}
    (ha : x.regs a < L) (hv : x.mem (x.regs a) = v) :
    ExecBounded (B := .standard) w L (.op (.load d a)) x (x.set d v) 1 :=
  hv ▸ ExecBounded.load ha

private theorem execBounded_store_lt {r w L : ℕ} {a s : Fin r} {x : Data r} {k v : ℕ}
    (ha : x.regs a = k) (hs : x.regs s = v) (hk : k < L) :
    ExecBounded (B := .standard) w L (.op (.store a s)) x (x.write k v) 1 :=
  ha ▸ hs ▸ ExecBounded.store (ha ▸ hk)

private def friendlyInitPreCode (nReg nWork : ℕ) (srcL srcX : Fin nReg) (s cOp : ℕ) :
    Code .standard (nReg + nWork + 8) :=
  let N := nReg + nWork + 8
  let rLim : Fin N := ⟨nReg + nWork + 2, by omega⟩
  let rIdx : Fin N := ⟨nReg + nWork + 3, by omega⟩
  let rZero : Fin N := ⟨nReg + nWork + 4, by omega⟩
  let rOne : Fin N := ⟨nReg + nWork + 5, by omega⟩
  let rTwo : Fin N := ⟨nReg + nWork + 6, by omega⟩
  let rTmp : Fin N := ⟨nReg + nWork + 7, by omega⟩
  .seq (.op (.const rOne 1)) (.seq (.op (.const rTwo 2))
    (.seq (.op (.load ⟨srcL.val, by omega⟩ rOne)) (.seq (.op (.load ⟨srcX.val, by omega⟩ rTwo))
      (.seq (.op (.copy rTmp ⟨srcL.val, by omega⟩)) (.seq (.op (.const rZero (s + 1)))
        (.seq (.op (Op.bin .add rTmp rTmp rZero)) (.seq (.op (.const rIdx cOp))
          (.seq (.op (Op.bin .mul rIdx rIdx rTmp))
            (.seq (.op (.const rLim 1)) (.seq (.op (Op.bin .shiftLeft rLim rLim rIdx))
              (.op (.const rTmp 0))))))))))))

private def friendlyInitCode (nReg nWork : ℕ) (srcL srcX : Fin nReg) (s cOp : ℕ) :
    Code .standard (nReg + nWork + 8) :=
  let N := nReg + nWork + 8
  .seq (friendlyInitPreCode nReg nWork srcL srcX s cOp)
    (clearMemAndRegsCode ⟨nReg + nWork + 2, by omega⟩ ⟨nReg + nWork + 3, by omega⟩
      ⟨nReg + nWork + 4, by omega⟩ ⟨nReg + nWork + 5, by omega⟩ ⟨nReg + nWork + 6, by omega⟩)

private theorem friendlyInitCode_not_readsWidth (nReg nWork : ℕ) (srcL srcX : Fin nReg)
    (s cOp : ℕ) : ¬(friendlyInitCode nReg nWork srcL srcX s cOp).ReadsWidth := by
  simp [friendlyInitCode, friendlyInitPreCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin,
    clearMemAndRegsCode_not_readsWidth]

private theorem friendlyInitCode_pre {nReg nWork w s cOp L : ℕ} (srcL srcX : Fin nReg)
    (hne : srcL ≠ srcX) (hw : 2 ≤ w) (hcOp : 2 ≤ cOp) (hs1 : Fits w (s + 1))
    (hsum : Fits w (L + s + 1)) (hlim : Fits w (2 ^ (cOp * (L + s + 1)))) (x : Fin (2 ^ L)) :
    let N := nReg + nWork + 8
    let lim := 2 ^ (cOp * (L + s + 1))
    let rSrcL : Fin N := ⟨srcL.val, by omega⟩
    let rSrcX : Fin N := ⟨srcX.val, by omega⟩
    let rLim : Fin N := ⟨nReg + nWork + 2, by omega⟩
    let rIdx : Fin N := ⟨nReg + nWork + 3, by omega⟩
    let rZero : Fin N := ⟨nReg + nWork + 4, by omega⟩
    let rOne : Fin N := ⟨nReg + nWork + 5, by omega⟩
    let rTwo : Fin N := ⟨nReg + nWork + 6, by omega⟩
    ∃ d_pre, ExecBounded w lim (friendlyInitPreCode nReg nWork srcL srcX s cOp)
        (.init [L, x.val]) d_pre 12 ∧
      d_pre.mem = (Data.init [L, x.val] : Data N).mem ∧
      d_pre.regs rLim = lim ∧ d_pre.regs rSrcL = L ∧ d_pre.regs rSrcX = x.val ∧
      ∀ reg : Fin N, reg ≠ rLim → reg ≠ rIdx → reg ≠ rZero → reg ≠ rOne → reg ≠ rTwo →
        reg ≠ rSrcL → reg ≠ rSrcX → d_pre.regs reg = 0 := by
  intro N lim rSrcL rSrcX rLim rIdx rZero rOne rTwo
  let rTmp : Fin N := ⟨nReg + nWork + 7, by omega⟩
  have := srcL.isLt
  have := srcX.isLt
  have hsne : rSrcL ≠ rSrcX :=
    fun h => hne (Fin.ext (by simpa [rSrcL, rSrcX] using congrArg Fin.val h))
  have h4lim : 4 ≤ lim := Nat.pow_le_pow_right two_pos (by nlinarith : 2 ≤ cOp * (L + s + 1))
  have hf1 : Fits w (1 : ℕ) := fits_one (by omega)
  have hf2 : Fits w (2 : ℕ) := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right two_pos hw)
  have hcOp_fit : Fits w cOp :=
    ((Nat.le_mul_of_pos_right cOp (Nat.succ_pos _)).trans_lt Nat.lt_two_pow_self).trans hlim
  have hmul_fit : Fits w (cOp * (L + (s + 1))) :=
    Nat.lt_two_pow_self.trans (by simpa [Nat.add_assoc, Fits] using hlim)
  let d₂ := ((Data.init [L, x.val] : Data N).set rOne 1).set rTwo 2
  let d₄ := (d₂.set rSrcL L).set rSrcX x.val
  have hr1 : d₂.regs rOne = 1 := by wram_simp [d₂]
  have h3 := execBounded_load_lt (w := w) (L := lim) (d := rSrcL) (a := rOne) (x := d₂) (v := L)
    (by omega) (by
      rw [hr1]
      simp [d₂, Data.init])
  have hr2 : (d₂.set rSrcL L).regs rTwo = 2 := by wram_simp [d₂]
  have h4 := execBounded_load_lt (w := w) (L := lim) (d := rSrcX) (a := rTwo) (x := d₂.set rSrcL L)
    (v := x.val) (by omega) (by
      rw [hr2]
      simp [d₂, Data.init])
  have hreg8 : ∃ d_pre, ExecWithin w (.seq (.op (.copy rTmp rSrcL))
      (.seq (.op (.const rZero (s + 1)))
        (.seq (.op (Op.bin .add rTmp rTmp rZero)) (.seq (.op (.const rIdx cOp))
          (.seq (.op (Op.bin .mul rIdx rIdx rTmp)) (.seq (.op (.const rLim 1))
            (.seq (.op (Op.bin .shiftLeft rLim rLim rIdx)) (.op (.const rTmp 0)))))))))
      d₄ d_pre 8 ∧ d_pre.mem = d₄.mem ∧ d_pre.regs rLim = lim ∧
      d_pre.regs rSrcL = L ∧ d_pre.regs rSrcX = x.val ∧
      ∀ reg : Fin N, reg ≠ rLim → reg ≠ rIdx → reg ≠ rZero → reg ≠ rOne → reg ≠ rTwo →
        reg ≠ rSrcL → reg ≠ rSrcX → d_pre.regs reg = 0 := by
    wram_exec [d₄, d₂, Data.init, hs1,
      show Fits w (L + (s + 1)) from Nat.add_assoc L s 1 ▸ hsum, hcOp_fit, hmul_fit, hf1,
      show Fits w (1 <<< (cOp * (L + (s + 1)))) from by
        simpa [Nat.shiftLeft_eq, Nat.add_assoc] using hlim, fits_zero]
    refine ⟨rfl, by wram_simp [lim, Nat.shiftLeft_eq, Nat.one_mul, Nat.add_assoc],
      by wram_simp [d₄, d₂, Data.init], by wram_simp [d₄, d₂, Data.init],
      fun reg hL hI hZ hO hT hSL hSX => ?_⟩
    by_cases hrTmp : reg = rTmp
    · subst hrTmp
      wram_simp
    · wram_simp [d₄, d₂, Data.init]
  obtain ⟨d_pre, hex8, hm, hL, hSL, hSX, h0⟩ := hreg8
  dsimp only [friendlyInitPreCode]
  exact ⟨d_pre, ((ExecBounded.const hf1).seq ((ExecBounded.const hf2).seq
    (h3.seq (h4.seq (ExecBounded.of_execWithin_regOnly
      (by simp [IsRegOnlyCode, IsRegOnlyOp, Op.bin]) hex8))))).mono (by omega),
    hm, hL, hSL, hSX, h0⟩

private theorem friendlyInitCode_execBounded {nReg nWork w s cOp L : ℕ} (srcL srcX : Fin nReg)
    (hne : srcL ≠ srcX) (hw : 2 ≤ w) (hcOp : 2 ≤ cOp)
    (hs1 : Fits w (s + 1)) (hsum : Fits w (L + s + 1))
    (hlim : Fits w (2 ^ (cOp * (L + s + 1)))) (x : Fin (2 ^ L)) :
    let N := nReg + nWork + 8
    let lim := 2 ^ (cOp * (L + s + 1))
    let rSrcL : Fin N := ⟨srcL.val, by omega⟩
    let rSrcX : Fin N := ⟨srcX.val, by omega⟩
    let rLim : Fin N := ⟨nReg + nWork + 2, by omega⟩
    ∃ y, ExecBounded w lim (friendlyInitCode nReg nWork srcL srcX s cOp)
        (.init [L, x.val]) y (6 * lim + 22) ∧
      y.mem = (fun _ => 0) ∧ y.regs rSrcL = L ∧ y.regs rSrcX = x.val ∧ y.regs rLim = lim ∧
      ∀ reg, reg ≠ rSrcL → reg ≠ rSrcX → reg ≠ rLim → y.regs reg = 0 := by
  intro N lim rSrcL rSrcX rLim
  let rIdx : Fin N := ⟨nReg + nWork + 3, by omega⟩
  let rZero : Fin N := ⟨nReg + nWork + 4, by omega⟩
  let rOne : Fin N := ⟨nReg + nWork + 5, by omega⟩
  let rTwo : Fin N := ⟨nReg + nWork + 6, by omega⟩
  obtain ⟨d_pre, hpre, hm_pre, hL, hSL, hSX, h0⟩ :=
    friendlyInitCode_pre (nReg := nReg) (nWork := nWork) srcL srcX hne hw hcOp hs1 hsum hlim x
  have h4lim : 4 ≤ lim := Nat.pow_le_pow_right two_pos (by nlinarith : 2 ≤ cOp * (L + s + 1))
  have hnd : [rLim, rIdx, rZero, rOne, rTwo].Nodup := by
    simp [rLim, rIdx, rZero, rOne, rTwo, Fin.ext_iff]
  obtain ⟨y, hy, hm, hy0, hpres⟩ := clearMemAndRegsCode_execBounded (lim := lim)
    rLim rIdx rZero rOne rTwo hnd (by omega) d_pre hL hlim
    (fun a ha => hm_pre.symm ▸ init_pair_mem_ge (h4lim.trans ha))
  have hSL_ne : rSrcL ≠ rIdx ∧ rSrcL ≠ rZero ∧ rSrcL ≠ rOne ∧ rSrcL ≠ rTwo := by
    have := srcL.isLt
    exact ⟨Fin.ne_of_val_ne (by grind), Fin.ne_of_val_ne (by grind),
      Fin.ne_of_val_ne (by grind), Fin.ne_of_val_ne (by grind)⟩
  have hSX_ne : rSrcX ≠ rIdx ∧ rSrcX ≠ rZero ∧ rSrcX ≠ rOne ∧ rSrcX ≠ rTwo := by
    have := srcX.isLt
    exact ⟨Fin.ne_of_val_ne (by grind), Fin.ne_of_val_ne (by grind),
      Fin.ne_of_val_ne (by grind), Fin.ne_of_val_ne (by grind)⟩
  refine ⟨y, (hpre.seq hy).mono (by omega), hm,
    (hpres rSrcL hSL_ne.1 hSL_ne.2.1 hSL_ne.2.2.1 hSL_ne.2.2.2).trans hSL,
    (hpres rSrcX hSX_ne.1 hSX_ne.2.1 hSX_ne.2.2.1 hSX_ne.2.2.2).trans hSX,
    (hpres rLim (Fin.ne_of_val_ne (by grind)) (Fin.ne_of_val_ne (by grind))
      (Fin.ne_of_val_ne (by grind)) (Fin.ne_of_val_ne (by grind))).trans hL,
    fun reg hl hx hln => by
      have := hpres reg
      have := h0 reg
      grind⟩

private def friendlySubPreCode (nReg nWork : ℕ) (s0 s1 : Fin nReg) :
    Code .standard (nReg + nWork + 8) :=
  let N := nReg + nWork + 8
  let rZero : Fin N := ⟨nReg + nWork + 4, by omega⟩
  let rOne : Fin N := ⟨nReg + nWork + 5, by omega⟩
  let rTwo : Fin N := ⟨nReg + nWork + 6, by omega⟩
  .seq (.op (.const rZero 0)) (.seq (.op (.const rOne 1)) (.seq (.op (.const rTwo 2))
    (.seq (.op (.store rZero rTwo)) (.seq (.op (.store rOne ⟨s0.val, by omega⟩))
      (.op (.store rTwo ⟨s1.val, by omega⟩))))))

private def friendlySubCode (nReg nWork rSub : ℕ) (hr : rSub + 3 ≤ nWork)
    (d s0 s1 : Fin nReg) (p : Program .standard rSub) : Code .standard (nReg + nWork + 8) :=
  let N := nReg + nWork + 8
  let rZero : Fin N := ⟨nReg + nWork + 4, by omega⟩
  let rOne : Fin N := ⟨nReg + nWork + 5, by omega⟩
  let rTwo : Fin N := ⟨nReg + nWork + 6, by omega⟩
  let wMap : Fin (rSub + 3) → Fin N := fun j => ⟨nReg + j.val, by omega⟩
  .seq (friendlySubPreCode nReg nWork s0 s1)
    (.seq ((ofProgramCode p).rename wMap)
      (.seq (.op (.copy ⟨d.val, by omega⟩ (wMap ⟨rSub + 2, by omega⟩)))
        (.seq (clearMappedCode wMap)
          (clearMemAndRegsCode ⟨nReg + nWork + 2, by omega⟩ ⟨nReg + nWork + 3, by omega⟩
            rZero rOne rTwo))))

private theorem friendlySubCode_not_readsWidth (nReg nWork rSub : ℕ) (hr : rSub + 3 ≤ nWork)
    (d s0 s1 : Fin nReg) (p : Program .standard rSub) (hnw : ¬p.ReadsWidth) :
    ¬(friendlySubCode nReg nWork rSub hr d s0 s1 p).ReadsWidth := by
  simp only [friendlySubCode, friendlySubPreCode, Code.ReadsWidth, Op.ReadsWidth,
    Code.readsWidth_rename, ofProgramCode_not_readsWidth hnw, clearMappedCode_not_readsWidth,
    clearMemAndRegsCode_not_readsWidth]
  decide

private theorem friendlySubCode_pre {nReg nWork w rSub k lim : ℕ}
    (s0 s1 : Fin nReg) (hw : 2 ≤ w) (h4lim : 4 ≤ lim) (x : Fin (2 ^ k))
    (dat : Data (nReg + nWork + 8)) (hmem : dat.mem = (fun _ => 0))
    (hk : dat.regs ⟨s0.val, by omega⟩ = k) (hx : dat.regs ⟨s1.val, by omega⟩ = x.val) :
    let N := nReg + nWork + 8
    let rZero : Fin N := ⟨nReg + nWork + 4, by omega⟩
    let rOne : Fin N := ⟨nReg + nWork + 5, by omega⟩
    let rTwo : Fin N := ⟨nReg + nWork + 6, by omega⟩
    let d₁ : Data N :=
      { regs := Function.update (Function.update (Function.update dat.regs rZero 0) rOne 1) rTwo 2
        mem := (Data.init [k, x.val] : Data rSub).mem }
    ExecBounded (B := .standard) w lim (friendlySubPreCode nReg nWork s0 s1) dat d₁ 6 := by
  intro N rZero rOne rTwo d₁
  have := s0.isLt
  have := s1.isLt
  have hf1 : Fits w (1 : ℕ) := fits_one (by omega)
  have hf2 : Fits w (2 : ℕ) := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right two_pos hw)
  let p2 := ((dat.set rZero 0).set rOne 1).set rTwo 2
  have hs0 := execBounded_store_lt (w := w) (L := lim) (a := rZero) (s := rTwo) (x := p2)
    (k := 0) (v := 2) (by wram_simp [p2]) (by wram_simp [p2]) (by omega)
  have hs1 := execBounded_store_lt (w := w) (L := lim) (a := rOne) (s := ⟨s0.val, by omega⟩)
    (x := p2.write 0 2) (k := 1) (v := k) (by wram_simp [p2]) (by wram_simp [p2, hk]) (by omega)
  have hs2 := execBounded_store_lt (w := w) (L := lim) (a := rTwo) (s := ⟨s1.val, by omega⟩)
    (x := (p2.write 0 2).write 1 k) (k := 2) (v := x.val) (by wram_simp [p2])
    (by wram_simp [p2, hx]) (by omega)
  have hm : (((p2.write 0 2).write 1 k).write 2 x.val) = d₁ :=
    Data.ext rfl (funext fun a => by
      rcases a with _ | _ | _ | a <;> simp [p2, d₁, Data.write, Data.set, hmem, Data.init])
  dsimp only [friendlySubPreCode]
  exact (ExecBounded.const (fits_zero w)).seq ((ExecBounded.const hf1).seq
    ((ExecBounded.const hf2).seq (hs0.seq (hs1.seq (hm ▸ hs2)))))

private theorem friendlySubCode_comap {nReg nWork rSub k : ℕ} (hr : rSub + 3 ≤ nWork)
    (x : Fin (2 ^ k)) (dat : Data (nReg + nWork + 8))
    (hr0 : ∀ {m : ℕ} (hm : m < nReg + nWork + 8),
      nReg ≤ m → nReg + nWork + 2 ≠ m → dat.regs ⟨m, hm⟩ = 0) :
    let N := nReg + nWork + 8
    let wMap : Fin (rSub + 3) → Fin N := fun j => ⟨nReg + j.val, by omega⟩
    let d₁ : Data N :=
      { regs := Function.update (Function.update (Function.update dat.regs
          ⟨nReg + nWork + 4, by omega⟩ 0) ⟨nReg + nWork + 5, by omega⟩ 1)
          ⟨nReg + nWork + 6, by omega⟩ 2
        mem := (Data.init [k, x.val] : Data rSub).mem }
    d₁.comap wMap = embedData ![0, 0, 0] (.init [k, x.val]) := by
  intro N wMap d₁
  have hreg (j : Fin (rSub + 3)) : d₁.regs (wMap j) = 0 := by
    have h0 := hr0 (m := nReg + j.val) (by omega) (by omega) (by omega)
    dsimp only [d₁, wMap]
    simp only [Function.update_apply]
    grind
  refine Data.ext (funext (Fin.addCases (fun a => by simp [Data.comap, embedData, hreg])
    (fun u => by fin_cases u <;> simp [Data.comap, embedData, hreg]))) rfl

private theorem friendlySubCode_post {nReg nWork rSub v : ℕ} (hr : rSub + 3 ≤ nWork)
    (d : Fin nReg) (dat d₃ d₄ d₂ : Data (nReg + nWork + 8))
    (hr0 : ∀ {m : ℕ} (hm : m < nReg + nWork + 8),
      nReg ≤ m → nReg + nWork + 2 ≠ m → dat.regs ⟨m, hm⟩ = 0)
    (hm4 : d₄.mem = dat.mem)
    (h3_0 : ∀ u : Fin (rSub + 3), d₃.regs ⟨nReg + u.val, by omega⟩ = 0)
    (hpres3 : ∀ reg : Fin (nReg + nWork + 8),
      (∀ u : Fin (rSub + 3), (⟨nReg + u.val, by omega⟩ : Fin (nReg + nWork + 8)) ≠ reg) →
      d₃.regs reg = (d₂.set ⟨d.val, by omega⟩ v).regs reg)
    (h4_0 : d₄.regs ⟨nReg + nWork + 3, by omega⟩ = 0 ∧
      d₄.regs ⟨nReg + nWork + 4, by omega⟩ = 0 ∧ d₄.regs ⟨nReg + nWork + 5, by omega⟩ = 0 ∧
      d₄.regs ⟨nReg + nWork + 6, by omega⟩ = 0)
    (hpres4 : ∀ reg : Fin (nReg + nWork + 8),
      reg ≠ ⟨nReg + nWork + 3, by omega⟩ → reg ≠ ⟨nReg + nWork + 4, by omega⟩ →
      reg ≠ ⟨nReg + nWork + 5, by omega⟩ → reg ≠ ⟨nReg + nWork + 6, by omega⟩ →
      d₄.regs reg = d₃.regs reg)
    (hd2_out : ∀ reg : Fin (nReg + nWork + 8),
      (∀ u : Fin (rSub + 3), (⟨nReg + u.val, by omega⟩ : Fin (nReg + nWork + 8)) ≠ reg) →
      reg ≠ ⟨nReg + nWork + 4, by omega⟩ → reg ≠ ⟨nReg + nWork + 5, by omega⟩ →
      reg ≠ ⟨nReg + nWork + 6, by omega⟩ → d₂.regs reg = dat.regs reg) :
    d₄ = dat.set ⟨d.val, by omega⟩ v := by
  let N := nReg + nWork + 8
  let rDst : Fin N := ⟨d.val, by omega⟩
  let rIdx : Fin N := ⟨nReg + nWork + 3, by omega⟩
  let rZero : Fin N := ⟨nReg + nWork + 4, by omega⟩
  let rOne : Fin N := ⟨nReg + nWork + 5, by omega⟩
  let rTwo : Fin N := ⟨nReg + nWork + 6, by omega⟩
  let wMap : Fin (rSub + 3) → Fin N := fun j => ⟨nReg + j.val, by omega⟩
  have hdl := d.isLt
  refine Data.ext (funext fun reg => ?_) hm4
  by_cases hrw : ∃ u, wMap u = reg
  · obtain ⟨u, rfl⟩ := hrw
    have := hpres4 (wMap u)
    have := h3_0 u
    have := hr0 (m := nReg + u.val) (by omega) (by omega) (by omega)
    grind
  · have hnw : ∀ u, wMap u ≠ reg := fun u hu => hrw ⟨u, hu⟩
    have := hpres4 reg
    have := hpres3 reg hnw
    have := hd2_out reg hnw
    by_cases htail : reg = rIdx ∨ reg = rZero ∨ reg = rOne ∨ reg = rTwo
    · have := hr0 reg.isLt (by grind) (by grind)
      grind
    · grind

private theorem friendlySubCode_execBounded {nReg nWork w rSub cOp lim k t v : ℕ}
    (hr : rSub + 3 ≤ nWork) (d s0 s1 : Fin nReg) (p : Program .standard rSub) (hnw : ¬p.ReadsWidth)
    (hcOp : 2 ≤ cOp) (hw : 2 ≤ w) (hw0 : cOp * (k + 1) ≤ w) (hlen : Fits w p.length)
    (hlim_le : 2 ^ (cOp * (k + 1)) ≤ lim) (hlim_fit : Fits w lim)
    (x : Fin (2 ^ k)) (dat : Data (nReg + nWork + 8)) (hmem : dat.mem = (fun _ => 0))
    (hrlim : dat.regs ⟨nReg + nWork + 2, by omega⟩ = lim)
    (hr0 : ∀ {m : ℕ} (hm : m < nReg + nWork + 8),
      nReg ≤ m → nReg + nWork + 2 ≠ m → dat.regs ⟨m, hm⟩ = 0)
    (hk : dat.regs ⟨s0.val, by omega⟩ = k) (hx : dat.regs ⟨s1.val, by omega⟩ = x.val)
    (he : Executes (cOp * (k + 1)) p (.init [k, x.val]) v t) :
    ExecBounded w lim (friendlySubCode nReg nWork rSub hr d s0 s1 p) dat
      (dat.set ⟨d.val, by omega⟩ v) ((2 * p.length + 6) * t + rSub + 6 * lim + 20) := by
  let N := nReg + nWork + 8
  let rLim : Fin N := ⟨nReg + nWork + 2, by omega⟩
  let rIdx : Fin N := ⟨nReg + nWork + 3, by omega⟩
  let rZero : Fin N := ⟨nReg + nWork + 4, by omega⟩
  let rOne : Fin N := ⟨nReg + nWork + 5, by omega⟩
  let rTwo : Fin N := ⟨nReg + nWork + 6, by omega⟩
  let rDst : Fin N := ⟨d.val, by omega⟩
  let wMap : Fin (rSub + 3) → Fin N := fun j => ⟨nReg + j.val, by omega⟩
  let d₁ : Data N :=
    ⟨Function.update (Function.update (Function.update dat.regs rZero 0) rOne 1) rTwo 2,
      (Data.init [k, x.val] : Data rSub).mem⟩
  have h4lim : 4 ≤ lim :=
    ((by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right two_pos (by nlinarith))).trans hlim_le
  have hin : InputFits (cOp * (k + 1)) [k, x.val] := inputFits_pair_of_le hcOp x
  obtain ⟨y_p, hyp_bnd, hymem, hyval, _⟩ :=
    ofProgramCode_execBounded hnw (by omega : 1 ≤ w) hw0 hlen.le (Data.Bounded.init hin) he
  have hinjW : Function.Injective wMap := fun _ _ h => Fin.ext (by simpa [wMap] using h)
  have hren := ExecBounded.rename hinjW (x' := d₁) ((show d₁.comap wMap = embedData ![0, 0, 0]
    (.init [k, x.val]) from friendlySubCode_comap hr x dat hr0).symm ▸ hyp_bnd.mono_bound hlim_le)
  let d₂ := y_p.extend wMap d₁
  have hcopy : ExecBounded w lim (.op (.copy (B := .standard) rDst (wMap ⟨rSub + 2, by omega⟩))) d₂
      (d₂.set rDst v) 1 := ((Data.extend_regs_of_eq hinjW _ _ _ _ rfl).trans hyval) ▸
    ExecBounded.copy
  obtain ⟨d₃, hd₃, hm3, h3_0, hpres3⟩ := clearMappedCode_execBounded (L := lim) (w := w) wMap
    (d₂.set rDst v)
  have hwL : ∀ u : Fin (rSub + 3), wMap u ≠ rLim := fun u => Fin.ne_of_val_ne (by grind)
  have hnd : [rLim, rIdx, rZero, rOne, rTwo].Nodup := by
    simp [rLim, rIdx, rZero, rOne, rTwo, Fin.ext_iff]
  have hLim_d3 : d₃.regs rLim = lim := by
    rw [hpres3 rLim hwL, Data.set_regs_of_ne (Fin.ne_of_val_ne (by grind)),
      Data.extend_regs_of_forall_ne _ _ _ hwL]
    dsimp only [d₁]
    simp only [Function.update_apply]
    grind
  obtain ⟨d₄, hd₄, hm4, h4_0, hpres4⟩ := clearMemAndRegsCode_execBounded (lim := lim)
    rLim rIdx rZero rOne rTwo hnd (by omega) d₃ hLim_d3 hlim_fit (fun a ha => by
      rw [hm3, show (d₂.set rDst v).mem a = y_p.mem a from rfl, hymem a (hlim_le.trans ha)]
      exact init_pair_mem_ge (h4lim.trans ha))
  exact (friendlySubCode_post hr d dat d₃ d₄ d₂ hr0 (hm4.trans hmem.symm) h3_0 hpres3 h4_0
    hpres4 (fun reg hnw h2 h3 h4 => by
      rw [Data.extend_regs_of_forall_ne _ _ _ hnw]
      dsimp only [d₁, rZero, rOne, rTwo]
      update_simp)) ▸
    ((friendlySubCode_pre (nWork := nWork) (rSub := rSub) s0 s1 hw h4lim x dat hmem hk hx).seq
      (hren.seq (hcopy.seq (hd₃.seq hd₄)))).mono (by omega)

private theorem expandCode_capBitOps {B : Basis} {q r r' : ℕ} {ops : Fin q → BitOp}
    {cF : Op (extendBitOps B ops (fun _ => none)) r → Code .standard r'}
    {cC : (kMax : ℕ) → Op (extendBitOps B ops (fun _ => some kMax)) r → Code .standard r'}
    (h1 : ∀ kMax d v, cC kMax (.const d v) = cF (.const d v))
    (h2 : ∀ kMax d s, cC kMax (.copy d s) = cF (.copy d s))
    (h3 : ∀ kMax f d args, cC kMax (.alu (.inl f) d args) = cF (.alu (.inl f) d args))
    (h4 : ∀ kMax i d args, cC kMax (.alu (.inr i) d args) = cF (.alu (.inr i) d args))
    (h5 : ∀ kMax d a, cC kMax (.load d a) = cF (.load d a))
    (h6 : ∀ kMax a s, cC kMax (.store a s) = cF (.store a s))
    (liftReg : Fin r → Fin r') (kMax : ℕ) (c : Code (extendBitOps B ops (fun _ => none)) r) :
    expandCode (cC kMax) liftReg (capBitOps kMax c) = expandCode cF liftReg c := by
  induction c with
  | skip | rand _ _ => rfl
  | op o =>
    cases o with
    | const d v => exact h1 kMax d v
    | copy d s => exact h2 kMax d s
    | alu f d args => cases f with | inl f => exact h3 _ f _ _ | inr i => exact h4 _ i _ _
    | load d a => exact h5 kMax d a
    | store a s => exact h6 kMax a s
  | seq _ _ ih1 ih2 => exact congrArg₂ Code.seq ih1 ih2
  | branch _ _ _ ih1 ih2 => exact congrArg₂ (Code.branch _) ih1 ih2
  | loop _ _ ih => exact congrArg (Code.loop _) ih
  | loopUntil _ _ ih => exact congrArg (Code.loopUntil _) ih

private def localCappedSim (B : Basis) {q : ℕ} (ops : Fin q → BitOp) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) :
    (extendBitOps B ops (fun _ => some k₁)).Simulates
      (extendBitOps B ops (fun _ => some k₂)) where
  toFun := id
  arity_eq _ := rfl
  eval_some w f args {v} h := by
    cases f with
    | inl g => exact h
    | inr i =>
      obtain ⟨hcap, hx, rfl⟩ := extendBitOps_interp_inr_eq_some.mp h
      exact extendBitOps_interp_inr_eq_some.mpr
        ⟨fun cap hc => (hcap k₁ rfl).trans (Option.some.inj hc ▸ hk), hx, rfl⟩
  readsWidth_of_map _ h := h

private theorem capBitOps_mapSimulates_capped {q r : ℕ} (ops : Fin q → BitOp) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (c : Code (extendBitOps .standard ops (fun _ => none)) r) :
    (capBitOps k₁ c).mapSimulates (localCappedSim .standard ops hk) = capBitOps k₂ c := by
  induction c with
  | skip | rand _ _ => rfl
  | op o => cases o with | alu f _ _ => cases f <;> rfl | const | copy | load | store => rfl
  | seq _ _ ih1 ih2 | branch _ _ _ ih1 ih2 =>
    simp only [capBitOps, Code.mapSimulates, Cslib.Program.Code.map, id_eq] at ih1 ih2 ⊢
    simp [ih1, ih2]
  | loop _ _ ih | loopUntil _ _ ih =>
    simp only [capBitOps, Code.mapSimulates, Cslib.Program.Code.map, id_eq] at ih ⊢
    simp [ih]

private theorem pairData_bounded {r w : ℕ} (a b : Fin r) {va vb : ℕ} {mem : ℕ → ℕ}
    (ha : Fits w va) (hb : Fits w vb) (hm : ∀ addr, Fits w (mem addr)) :
    ({ regs := Function.update (Function.update (fun _ => 0) a va) b vb,
       mem := mem } : Data r).Bounded w :=
  ⟨fun i => by grind [Function.update_apply, fits_zero], hm⟩

private theorem expandCode_stdOp_execBounded {q r N w lim K : ℕ} {ops : Fin q → BitOp}
    {caps? : Fin q → Option ℕ} (regMap : Fin r → Fin N) (emb : Data r → Data N)
    (compileOp : Op (extendBitOps .standard ops caps?) r → Code .standard N)
    (hK : 1 ≤ K) (hconst : ∀ d v, compileOp (.const d v) = .op (.const (regMap d) v))
    (hcopy : ∀ d s, compileOp (.copy d s) = .op (.copy (regMap d) (regMap s)))
    (halu_std : ∀ g d args,
      compileOp (.alu (Sum.inl g) d args) = .op (.alu g (regMap d) (regMap ∘ args)))
    (hreg : ∀ z a, (emb z).regs (regMap a) = z.regs a)
    (hset : ∀ z a v, emb (z.set a v) = (emb z).set (regMap a) v)
    (o : Op (extendBitOps .standard ops caps?) r) (z u : Data r)
    (ho : IsRegOnlyOp o) (hno : ∀ i d args, o ≠ .alu (Sum.inr i) d args)
    (heo : o.eval w z = some u) :
    ExecBounded w lim (compileOp o) (emb z) (emb u) K := by
  cases o with
  | const d v =>
    simp only [Op.eval_const, Data.put] at heo
    split_ifs at heo with hv
    obtain rfl := Option.some.inj heo
    exact hconst d v ▸ (hset z d v).symm ▸ (ExecBounded.const hv).mono hK
  | copy d s =>
    obtain rfl := Option.some.inj (by simpa [Op.eval] using heo)
    rw [hcopy d s, hset, ← hreg z s]
    exact ExecBounded.copy.mono hK
  | load _ _ | store _ _ => exact ho.elim
  | alu f d args =>
    cases f with
    | inl g =>
      have heo' := lift_stdAlu_eval (B := .standard) regMap emb (fun a v => (hset z a v).symm)
        (show (Op.alu g d args : Op .standard r).eval w z = some u from heo)
      exact halu_std g d args ▸ (ExecBounded.op (B := .standard)
        (Op.BoundedAccess.of_isRegOnly (by simp [IsRegOnlyOp])) heo').mono hK
    | inr i => exact (hno i d args rfl).elim

private theorem expandCode_extendBitOps_execBounded {q r N w lim K : ℕ} {ops : Fin q → BitOp}
    {caps? : Fin q → Option ℕ} (regMap : Fin r → Fin N) (emb : Data r → Data N)
    (Inv : Data r → Prop)
    (compileOp : Op (extendBitOps .standard ops caps?) r → Code .standard N)
    (hK : 1 ≤ K) (hconst : ∀ d v, compileOp (.const d v) = .op (.const (regMap d) v))
    (hcopy : ∀ d s, compileOp (.copy d s) = .op (.copy (regMap d) (regMap s)))
    (halu_std : ∀ g d args,
      compileOp (.alu (Sum.inl g) d args) = .op (.alu g (regMap d) (regMap ∘ args)))
    (hreg : ∀ z a, (emb z).regs (regMap a) = z.regs a)
    (hset : ∀ z a v, emb (z.set a v) = (emb z).set (regMap a) v)
    (hinv : ∀ (o : Op (extendBitOps .standard ops caps?) r) z u,
      IsRegOnlyOp o → Inv z → o.eval w z = some u → Inv u)
    (hinr : ∀ i d args z u, Inv z →
      (Op.alu (Sum.inr i) d args : Op (extendBitOps .standard ops caps?) r).eval w z = some u →
      ∃ y, ExecBounded w lim (compileOp (.alu (Sum.inr i) d args)) (emb z) y K ∧
        y = emb u ∧ Inv u)
    {c : Code (extendBitOps .standard ops caps?) r} {x y : Data r} {T : ℕ}
    (hc : Code.AllOps IsRegOnlyOp c) (hx : Inv x) (hex : ExecBounded w 0 c x y T) :
    ∃ y', ExecBounded w lim (expandCode compileOp regMap c) (emb x) y' (K * T) ∧
      y' = emb y ∧ Inv y := by
  obtain ⟨hex', hy⟩ := expandCode_execBounded_inv (L' := lim) (liftReg := regMap) emb
    (fun z => Inv z) IsRegOnlyOp hK
    (fun t z => by
      simp only [Cond.holds_rename]
      cases t <;> simp [Cond.Holds, Data.comap, hreg])
    (fun o z u ho _ hz heo => by
      have hiu : Inv u := hinv o z u ho hz heo
      cases o with
      | alu f d args =>
        cases f with
        | inl g =>
          exact ⟨expandCode_stdOp_execBounded regMap emb compileOp hK hconst hcopy halu_std
            hreg hset _ z u ho (fun _ _ _ h => by cases h) heo, hiu⟩
        | inr i =>
          obtain ⟨_, hstep, rfl, hiu'⟩ := hinr i d args z u hz heo
          exact ⟨hstep, hiu'⟩
      | const _ _ | copy _ _ | load _ _ | store _ _ =>
        exact ⟨expandCode_stdOp_execBounded regMap emb compileOp hK hconst hcopy halu_std
          hreg hset _ z u ho (fun _ _ _ h => by cases h) heo, hiu⟩)
    hc hx hex
  exact ⟨_, hex', rfl, hy⟩

private def friendlyCompileOp {q nReg nWork : ℕ} {ops : Fin q → BitOp}
    (rSub : Fin q → ℕ) (pSub : ∀ i, Program .standard (rSub i))
    (hrSub : ∀ i, rSub i + 3 ≤ nWork) {caps? : Fin q → Option ℕ} :
    Op (extendBitOps .standard ops caps?) nReg → Code .standard (nReg + nWork + 8)
  | .const d v => .op (.const ⟨d.val, by omega⟩ v)
  | .copy d s => .op (.copy ⟨d.val, by omega⟩ ⟨s.val, by omega⟩)
  | .load _ _ | .store _ _ => .skip
  | .alu (Sum.inl f) d args =>
    .op (.alu f ⟨d.val, by omega⟩ (fun j => ⟨(args j).val, by omega⟩))
  | .alu (Sum.inr i) d args =>
    friendlySubCode nReg nWork (rSub i) (hrSub i) d
      (args ⟨0, by simp [extendBitOps]⟩) (args ⟨1, by simp [extendBitOps]⟩) (pSub i)

private def friendlyFullCode {q nReg nWork : ℕ} {ops : Fin q → BitOp}
    (rSub : Fin q → ℕ) (pSub : ∀ i, Program .standard (rSub i))
    (hrSub : ∀ i, rSub i + 3 ≤ nWork) (srcL srcX : Fin nReg) (s cOp : ℕ)
    (code : Code (extendBitOps .standard ops (fun _ => none)) nReg) :
    Code .standard (nReg + nWork + 8) :=
  .seq (friendlyInitCode nReg nWork srcL srcX s cOp)
    (expandCode (friendlyCompileOp rSub pSub hrSub) (fun u => ⟨u.val, by omega⟩) code)

private theorem friendlyFullCode_not_readsWidth {q nReg nWork : ℕ} {ops : Fin q → BitOp}
    (rSub : Fin q → ℕ) (pSub : ∀ i, Program .standard (rSub i))
    (hrSub : ∀ i, rSub i + 3 ≤ nWork) (hp : ∀ i, ¬(pSub i).ReadsWidth)
    (srcL srcX : Fin nReg) (s cOp : ℕ)
    {code : Code (extendBitOps .standard ops (fun _ => none)) nReg} (hcode : ¬code.ReadsWidth) :
    ¬(friendlyFullCode rSub pSub hrSub srcL srcX s cOp code).ReadsWidth := by
  refine not_or.mpr ⟨friendlyInitCode_not_readsWidth nReg nWork srcL srcX s cOp,
    expandCode_not_readsWidth (fun o ho => ?_) hcode⟩
  cases o with
  | const | copy | load | store => exact id
  | alu f _ _ =>
    cases f with
    | inl g => exact ho
    | inr i =>
      exact friendlySubCode_not_readsWidth nReg nWork (rSub i) (hrSub i) _ _ _ (pSub i) (hp i)

private theorem friendly_arith_bounds {cOp L s T nWork Lmax C : ℕ}
    (hc2 : 2 ≤ cOp)
    (hMC : (2 * Lmax + 15 + nWork + 25) * (T + 1) + 40 + cOp * (s + 2) ≤ C) :
    let M := (2 * Lmax + 15 + nWork + 25) * (T + 1) + 40
    let w := C * (L + 1)
    let lim := 2 ^ (cOp * (L + s + 1))
    let K_step := (2 * Lmax + 6) * lim + nWork + 6 * lim + 20
    2 ≤ w ∧ cOp * (L + s + 1) < w ∧ s + 1 < w ∧ L + s + 1 < w ∧ Lmax < M ∧ M ≤ C ∧
      6 * lim + 22 + K_step * T + 1 ≤ 2 ^ w := by
  intro M w lim K_step
  have hM1 : 40 ≤ M := Nat.le_add_left 40 _
  have hC2 : 2 ≤ C :=
    ((by decide : 2 ≤ 40).trans hM1).trans ((Nat.le_add_right M _).trans hMC)
  have hw2 : 2 ≤ w := (by omega : 2 ≤ 2 * (L + 1)).trans (Nat.mul_le_mul_right _ hC2)
  have hcMC : cOp ≤ M + cOp * (s + 2) := (Nat.le_mul_of_pos_right cOp (by omega)).trans
    (Nat.le_add_left _ _)
  have hlim_exp : cOp * (L + s + 1) < w := by
    have h_mulL : cOp * L ≤ cOp * (s + 2) * L := Nat.mul_le_mul_right L (by nlinarith only [hc2])
    have h1 : cOp * (L + s + 1) < (M + cOp * (s + 2)) * (L + 1) := by
      nlinarith only [hc2, hM1, h_mulL]
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hMC)
  have hs_w : s + 1 < w := (by nlinarith only [hc2] : s + 1 < cOp * (s + 2)).trans_le
    ((by omega : cOp * (s + 2) ≤ C).trans (Nat.le_mul_of_pos_right C (by omega)))
  have hLs_w : L + s + 1 < w :=
    (by nlinarith only [hc2] : L + s + 1 < cOp * (L + s + 1)).trans hlim_exp
  have htime : 6 * lim + 22 + K_step * T + 1 ≤ 2 ^ w := by
    have h1 : 6 * lim + 22 + K_step * T + 1 =
        (6 + (2 * Lmax + 12) * T) * lim + ((nWork + 20) * T + 23) := by
      dsimp only [K_step]
      ring
    have h2 : (nWork + 20) * T + 23 ≤ ((nWork + 20) * T + 23) * lim :=
      Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ two_pos)
    have hT : (2 * Lmax + 12 + nWork + 20) * T ≤ (2 * Lmax + 15 + nWork + 25) * (T + 1) := by
      gcongr <;> omega
    have h3 : 6 + (2 * Lmax + 12) * T + ((nWork + 20) * T + 23) ≤ M := by
      dsimp only [M]
      linarith
    have h_exp_le : M + cOp * (L + s + 1) ≤ w :=
      (Nat.add_le_add (Nat.le_mul_of_pos_right M (Nat.zero_lt_succ L)) (Nat.mul_le_mul_left cOp
        ((Nat.le_add_left (L + s + 1) (s * L + L + 1)).trans_eq
          (by ring : s * L + L + 1 + (L + s + 1) = (s + 2) * (L + 1))))).trans
        (Nat.mul_assoc cOp (s + 2) (L + 1) ▸ ((Nat.add_mul M (cOp * (s + 2)) (L + 1)).symm.trans_le
          (Nat.mul_le_mul_right _ hMC)))
    exact ((by linarith [h1, h2] : _ ≤ _ * lim).trans (Nat.mul_le_mul_right lim h3)).trans
      ((Nat.mul_le_mul Nat.lt_two_pow_self.le le_rfl).trans ((pow_add 2 M
        (cOp * (L + s + 1))).symm.trans_le (Nat.pow_le_pow_right two_pos h_exp_le)))
  exact ⟨hw2, hlim_exp, hs_w, hLs_w, by
      dsimp only [M]
      nlinarith only [Nat.succ_pos T], by omega, htime⟩

private theorem extendBitOps_aluInr_some {q nReg w cap : ℕ} {ops : Fin q → BitOp}
    {i : Fin q} {d : Fin nReg}
    {args : Fin ((extendBitOps .standard ops (fun _ => some cap)).Arity (Sum.inr i)) → Fin nReg}
    {z u : Data nReg}
    (heo : (Op.alu (Sum.inr i) d args :
      Op (extendBitOps .standard ops (fun _ => some cap)) nReg).eval w z = some u) :
    let i0 : Fin ((extendBitOps .standard ops (fun _ => some cap)).Arity (Sum.inr i)) :=
      ⟨0, by simp [extendBitOps]⟩
    let i1 : Fin ((extendBitOps .standard ops (fun _ => some cap)).Arity (Sum.inr i)) :=
      ⟨1, by simp [extendBitOps]⟩
    z.regs (args i0) ≤ cap ∧
      ∃ h : z.regs (args i1) < 2 ^ z.regs (args i0),
        Fits w (ops i (z.regs (args i0)) ⟨z.regs (args i1), h⟩) ∧
        u = z.set d (ops i (z.regs (args i0)) ⟨z.regs (args i1), h⟩) := by
  intro i0 i1
  rcases Option.bind_eq_some_iff.mp heo with ⟨val, hval, hput⟩
  obtain ⟨hcap, hx, rfl⟩ := extendBitOps_interp_inr_eq_some.mp hval
  obtain ⟨hfit, rfl⟩ := Data.put_eq_some.mp hput
  exact ⟨hcap cap rfl, hx, hfit, rfl⟩

private theorem friendly_sub_step {q nReg nWork w cOp L s : ℕ}
    {ops : Fin q → BitOp} (rSub : Fin q → ℕ) (pSub : ∀ i, Program .standard (rSub i))
    (hrSub : ∀ i, rSub i + 3 ≤ nWork)
    (hpSpec : ∀ i, ¬(pSub i).ReadsWidth ∧ ∀ k (x : Fin (2 ^ k)),
      ∃ t ≤ 2 ^ (cOp * (k + 1)),
        Executes (cOp * (k + 1)) (pSub i) (.init [k, x.val]) (ops i k x) t)
    (srcL srcX : Fin nReg) (y_init : Data (nReg + nWork + 8))
    (hc2 : 2 ≤ cOp) (hw2 : 2 ≤ w) (hlim_exp : cOp * (L + s + 1) < w)
    (hlen_max : ∀ i, (pSub i).length < w)
    (hyLim : y_init.regs ⟨nReg + nWork + 2, by omega⟩ = 2 ^ (cOp * (L + s + 1)))
    (hy0 : ∀ reg : Fin (nReg + nWork + 8),
      reg ≠ ⟨srcL.val, by omega⟩ → reg ≠ ⟨srcX.val, by omega⟩ →
      reg ≠ ⟨nReg + nWork + 2, by omega⟩ → y_init.regs reg = 0) :
    let lift : Fin nReg → Fin (nReg + nWork + 8) := fun u => ⟨u.val, by omega⟩
    let lim := 2 ^ (cOp * (L + s + 1))
    let K_step := (2 * Finset.sup Finset.univ (fun i => (pSub i).length) + 6) * lim +
      nWork + 6 * lim + 20
    ∀ i d args z u, z.mem = (fun _ => 0) →
      (Op.alu (Sum.inr i) d args :
        Op (extendBitOps .standard ops (fun _ => some (L + s))) nReg).eval w z = some u →
      ∃ y, ExecBounded w lim (friendlyCompileOp rSub pSub hrSub (caps? := fun _ => some (L + s))
        (.alu (Sum.inr i) d args)) (z.extend lift y_init) y K_step ∧
        y = u.extend lift y_init ∧ u.mem = (fun _ => 0) := by
  intro lift lim K_step i d args z u hz_mem heo
  have hlinj : Function.Injective lift :=
    fun _ _ h => Fin.ext (by simpa [lift] using congrArg Fin.val h)
  obtain ⟨hk_le, hk2, _, rfl⟩ := extendBitOps_aluInr_some heo
  obtain ⟨t_p, ht_p, hex_p⟩ := (hpSpec i).2 (z.regs (args ⟨0, by simp [extendBitOps]⟩))
    ⟨z.regs (args ⟨1, by simp [extendBitOps]⟩), hk2⟩
  have h_mul_le : cOp * (z.regs (args ⟨0, by simp [extendBitOps]⟩) + 1) ≤ cOp * (L + s + 1) :=
    Nat.mul_le_mul_left cOp (Nat.succ_le_succ hk_le)
  have hsub := friendlySubCode_execBounded (hrSub i) d (args ⟨0, by simp [extendBitOps]⟩)
    (args ⟨1, by simp [extendBitOps]⟩) (pSub i) (hpSpec i).1 hc2 hw2
    (lt_of_le_of_lt h_mul_le hlim_exp).le (lt_of_lt_of_le (hlen_max i) Nat.lt_two_pow_self.le)
    (Nat.pow_le_pow_right two_pos h_mul_le) (Nat.pow_lt_pow_right Nat.one_lt_two hlim_exp)
    ⟨z.regs (args ⟨1, by simp [extendBitOps]⟩), hk2⟩ (z.extend lift y_init) hz_mem
    ((Data.extend_regs_of_forall_ne z y_init _ (fun a => Fin.ne_of_val_ne (Nat.ne_of_lt
      (a.isLt.trans_le (Nat.le_add_right nReg (nWork + 2)))))).trans hyLim)
    (fun {m} hm hnm hmL => (Data.extend_regs_of_forall_ne z y_init _
        (fun a => Fin.ne_of_val_ne (Nat.ne_of_lt (a.isLt.trans_le hnm)))).trans
      (hy0 ⟨m, hm⟩
        (Fin.ne_of_val_ne (Nat.ne_of_gt (srcL.isLt.trans_le hnm)))
        (Fin.ne_of_val_ne (Nat.ne_of_gt (srcX.isLt.trans_le hnm)))
        (Fin.ne_of_val_ne hmL.symm)))
    (Data.extend_regs_of_eq hlinj _ _ _ _ rfl) (Data.extend_regs_of_eq hlinj _ _ _ _ rfl) hex_p
  have hcost : (2 * (pSub i).length + 6) * t_p + rSub i + 6 * lim + 20 ≤ K_step := by
    have := Finset.le_sup (f := fun j => (pSub j).length) (Finset.mem_univ i)
    have := ht_p.trans (Nat.pow_le_pow_right two_pos h_mul_le)
    have := le_trans (Nat.le_add_right (rSub i) 3) (hrSub i)
    dsimp only [K_step, lim]
    gcongr
  exact ⟨_, ((Data.extend_set hlinj z y_init d _).symm ▸ hsub).mono hcost, rfl, hz_mem⟩

private theorem friendly_init_emb {nReg nWork L : ℕ} (srcL srcX : Fin nReg)
    (y_init : Data (nReg + nWork + 8)) (x : Fin (2 ^ L)) (hym : y_init.mem = (fun _ => 0))
    (hyL : y_init.regs ⟨srcL.val, by omega⟩ = L) (hyX : y_init.regs ⟨srcX.val, by omega⟩ = x.val)
    (hy0 : ∀ reg : Fin (nReg + nWork + 8),
      reg ≠ ⟨srcL.val, by omega⟩ → reg ≠ ⟨srcX.val, by omega⟩ →
      reg ≠ ⟨nReg + nWork + 2, by omega⟩ → y_init.regs reg = 0) :
    let lift : Fin nReg → Fin (nReg + nWork + 8) := fun u => ⟨u.val, by omega⟩
    let d₀ : Data nReg :=
      { regs := Function.update (Function.update (fun _ => 0) srcL L) srcX x.val
        mem := fun _ => 0 }
    y_init = d₀.extend lift y_init := by
  intro lift d₀
  have hlinj : Function.Injective lift :=
    fun _ _ h => Fin.ext (by simpa [lift] using congrArg Fin.val h)
  refine Data.ext (funext fun reg => ?_) hym
  by_cases h : ∃ j, lift j = reg
  · obtain ⟨j, rfl⟩ := h
    rw [Data.extend_regs_of_eq hlinj _ _ _ _ rfl]
    have := hy0 (lift j)
    dsimp only [d₀]
    simp only [Function.update_apply]
    grind [Function.Injective]
  · exact (Data.extend_regs_of_forall_ne d₀ y_init reg (fun j hj => h ⟨j, hj⟩)).symm

/-- Every `LookupTableFriendly` bit operation is `LookupTableCompatible`. -/
theorem LookupTableFriendly.toLookupTableCompatible {g : BitOp} :
    LookupTableFriendly g → LookupTableCompatible g := by
  rintro ⟨a, _, q, ops, hops, hrun⟩
  obtain ⟨s, T, w₀, nReg, srcL, srcX, dst, code, hne, hreg, hnw, hrun1⟩ := hrun 1 le_rfl
  let cOp := max 2 (Finset.sup Finset.univ fun i => Classical.choose (hops i))
  have hcOp : ∀ i, CompatibleAt cOp (ops i) := fun i => (Classical.choose_spec (hops i)).mono
    ((Finset.le_sup (f := fun j => Classical.choose (hops j)) (Finset.mem_univ i)).trans
      (le_max_right _ _))
  choose rSub pSub hpSpec using fun i => (hcOp i).2
  let nWork := Finset.sup Finset.univ rSub + 3
  let hrSub : ∀ i, rSub i + 3 ≤ nWork :=
    fun i => Nat.add_le_add_right (Finset.le_sup (Finset.mem_univ i)) 3
  let lift : Fin nReg → Fin (nReg + nWork + 8) := fun u => ⟨u.val, by omega⟩
  let Lmax := Finset.sup Finset.univ fun i => (pSub i).length
  let C := max 2 (max (a + w₀) ((2 * Lmax + 15 + nWork + 25) * (T + 1) + 40 + cOp * (s + 2)))
  refine ⟨C, le_max_left _ _, nReg + nWork + 8,
    (friendlyFullCode rSub pSub hrSub srcL srcX s cOp code).program (lift dst),
    Code.not_readsWidth_program (friendlyFullCode_not_readsWidth rSub pSub hrSub
      (fun i => (hpSpec i).1) srcL srcX s cOp hnw) _, fun L x => ?_⟩
  let w := C * (L + 1)
  have hc2 : 2 ≤ cOp := le_max_left _ _
  obtain ⟨hw2, hlim_exp, hs_w, hLs_w, hLmax, hMC', htime⟩ := friendly_arith_bounds
    (cOp := cOp) (L := L) (s := s) (T := T) (nWork := nWork) (Lmax := Lmax) (C := C) hc2
    ((le_max_right _ _).trans (le_max_right _ _))
  let d₀ : Data nReg :=
    ⟨Function.update (Function.update (fun _ => 0) srcL L) srcX x.val, fun _ => 0⟩
  obtain ⟨y_init, hy_init, hym, hyL, hyX, hyLim, hy0⟩ := friendlyInitCode_execBounded
    (nWork := nWork) (s := s) (L := L) srcL srcX hne hw2 hc2
    (lt_of_lt_of_le hs_w Nat.lt_two_pow_self.le) (lt_of_lt_of_le hLs_w Nat.lt_two_pow_self.le)
    (Nat.pow_lt_pow_right Nat.one_lt_two hlim_exp) x
  have h1aw : a + w₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hw_ge : a * L ≤ w ∧ w₀ ≤ w ∧ L < w := by
    dsimp only [w]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  obtain ⟨y_sub, hy_sub, hy_dst⟩ := hrun1 L w x d₀ (max_le hw_ge.1 hw_ge.2.1) (pairData_bounded
    srcL srcX (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos hw_ge.2.2.le))
    (x.isLt.trans (Nat.pow_lt_pow_right Nat.one_lt_two hw_ge.2.2)) (fun _ => fits_zero w))
    (by simp [d₀, Function.update_of_ne hne]) (by simp [d₀])
  have hlinj : Function.Injective lift := fun _ _ h => by simpa [lift, Fin.ext_iff] using h
  have hcap_ro := (capBitOps_isRegOnly (L + s) code).mpr hreg
  obtain ⟨_, hbody_ex, rfl, _⟩ := expandCode_extendBitOps_execBounded
    (lim := 2 ^ (cOp * (L + s + 1))) lift (fun z => z.extend lift y_init)
    (fun z => z.mem = (fun _ => 0)) (friendlyCompileOp rSub pSub hrSub) (Nat.le_add_left 1 _)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun z a => Data.extend_regs_of_eq hlinj z y_init a (lift a) rfl)
    (fun z a v => Data.extend_set hlinj z y_init a v)
    (fun _ _ _ ho hz heo => (isRegOnlyOp_mem_eq ho heo).trans hz)
    (friendly_sub_step (L := L) (s := s) rSub pSub hrSub hpSpec srcL srcX y_init hc2 hw2 hlim_exp
      (fun i => ((Finset.le_sup (f := fun j => (pSub j).length) (Finset.mem_univ i)).trans_lt
        hLmax).trans_le (hMC'.trans (Nat.le_mul_of_pos_right C (Nat.succ_pos L)))) hyLim hy0)
    (isRegOnlyCode_allOps hcap_ro) rfl
    (ExecBounded.of_execWithin_regOnly hcap_ro (Nat.div_one L ▸ hy_sub))
  rw [expandCode_capBitOps (cF := friendlyCompileOp rSub pSub hrSub) (cC := fun _ =>
    friendlyCompileOp rSub pSub hrSub) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) lift (L + s) code] at hbody_ex
  obtain ⟨n, hn, hex⟩ :=
    (((friendly_init_emb (nWork := nWork) srcL srcX y_init x hym hyL hyX hy0) ▸ hy_init).seq
      hbody_ex).toExecWithin
  exact ⟨n + 1, (Nat.add_le_add_right hn 1).trans htime,
    ((Data.extend_regs_of_eq hlinj y_sub y_init dst (lift dst) rfl).trans hy_dst) ▸
      hex.executes (lift dst)⟩

private theorem mixed_div_bound (cMax : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r, 1 ≤ r ∧ 2 * cMax ≤ r ∧
      ∀ N : ℕ, ((cMax + 1 : ℕ) : ℝ) * (N / r : ℕ) ≤ ε * N := by
  let r := max (2 * cMax) (max 1 ⌈((cMax + 1 : ℕ) : ℝ) / ε⌉₊)
  refine ⟨r, le_trans (le_max_left _ _) (le_max_right _ _), le_max_left _ _, fun N => ?_⟩
  have hrpos : (0 : ℝ) < r := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left _ _) (le_max_right _ _))
  have hdiv : ((N / r : ℕ) : ℝ) ≤ (N : ℝ) / r :=
    (le_div_iff₀ hrpos).mpr (by exact_mod_cast Nat.div_mul_le_self N r)
  have hc_le : ((cMax + 1 : ℕ) : ℝ) ≤ ε * r := mul_comm (r : ℝ) ε ▸ (div_le_iff₀ hε).mp
    ((Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)))
  exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans
    ((mul_le_mul_of_nonneg_right hc_le (div_nonneg (Nat.cast_nonneg N) hrpos.le)).trans_eq
      (by field_simp))

private theorem friendly_exp_sum_bound {qC qF qTab cMax r : ℕ} {ε : ℝ}
    (sF : Fin qF → ℕ) (qFSub : Fin qF → ℕ)
    (equiv : (Fin qC ⊕ Σ j : Fin qF, Fin (qFSub j)) ≃ Fin qTab)
    (subCap : ℕ → ℕ → Fin qTab → ℕ)
    (hCapC : ∀ Lc Lf i, subCap Lc Lf (equiv (.inl i)) = Lc)
    (hCapF : ∀ Lc Lf j u, subCap Lc Lf (equiv (.inr ⟨j, u⟩)) = Lf / r + sF j)
    (hLr : ∀ N : ℕ, ((cMax + 1 : ℕ) : ℝ) * (N / r : ℕ) ≤ ε * N) :
    ∃ C : ℕ, ∀ Lc Lf,
      ((∑ t : Fin qTab, 2 ^ (subCap Lc Lf t + 1) * 2 ^ (cMax * (subCap Lc Lf t + 1)) : ℕ) : ℝ)
        ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) := by
  let C := qC * 2 ^ (cMax + 1) + ∑ j : Fin qF, qFSub j * 2 ^ ((cMax + 1) * (sF j + 1))
  refine ⟨C, fun Lc Lf => ?_⟩
  have hC : ((∑ t : Fin qTab, 2 ^ (subCap Lc Lf t + 1) *
      2 ^ (cMax * (subCap Lc Lf t + 1)) : ℕ) : ℝ) =
      (∑ _ : Fin qC, ((2 ^ (Lc + 1) * 2 ^ (cMax * (Lc + 1)) : ℕ) : ℝ)) +
        ∑ j : Fin qF, ∑ _ : Fin (qFSub j),
          ((2 ^ (Lf / r + sF j + 1) * 2 ^ (cMax * (Lf / r + sF j + 1)) : ℕ) : ℝ) := by
    rw [Nat.cast_sum, ← Fintype.sum_equiv equiv (fun x => ((2 ^ (subCap Lc Lf (equiv x) + 1) *
      2 ^ (cMax * (subCap Lc Lf (equiv x) + 1)) : ℕ) : ℝ)) _ (fun _ => rfl),
      Fintype.sum_sum_type, Fintype.sum_sigma]
    push_cast
    simp [hCapC, hCapF]
  have h1 : (∑ _ : Fin qC, ((2 ^ (Lc + 1) * 2 ^ (cMax * (Lc + 1)) : ℕ) : ℝ)) =
      ((qC * 2 ^ (cMax + 1) : ℕ) : ℝ) * (2 : ℝ) ^ ((cMax + 1) * Lc) := by
    have heq : 2 ^ (Lc + 1) * 2 ^ (cMax * (Lc + 1)) = 2 ^ (cMax + 1) * 2 ^ ((cMax + 1) * Lc) := by
      rw [← pow_add, ← pow_add, show Lc + 1 + cMax * (Lc + 1) = cMax + 1 + (cMax + 1) * Lc by ring]
    simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [← Real.rpow_natCast (2 : ℝ) ((cMax + 1) * Lc)]
    push_cast
    ring
  have hF : (∑ j : Fin qF, ∑ _ : Fin (qFSub j),
      ((2 ^ (Lf / r + sF j + 1) * 2 ^ (cMax * (Lf / r + sF j + 1)) : ℕ) : ℝ)) ≤
      ((∑ j : Fin qF, qFSub j * 2 ^ ((cMax + 1) * (sF j + 1)) : ℕ) : ℝ) * (2 : ℝ) ^ (ε * Lf) := by
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have hexp : (((Lf / r + sF j + 1) + cMax * (Lf / r + sF j + 1) : ℕ) : ℝ) ≤
        ((cMax + 1) * (sF j + 1) : ℕ) + ε * Lf := by
      rw [show (Lf / r + sF j + 1) + cMax * (Lf / r + sF j + 1) =
        (cMax + 1) * (Lf / r) + (cMax + 1) * (sF j + 1) by ring]
      have hlr := hLr Lf
      cast_linarith
    have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_natCast] at hp
    have hsum : (∑ _ : Fin (qFSub j),
        ((2 ^ (Lf / r + sF j + 1) * 2 ^ (cMax * (Lf / r + sF j + 1)) : ℕ) : ℝ)) =
        (qFSub j : ℝ) * ((2 ^ ((Lf / r + sF j + 1) + cMax * (Lf / r + sF j + 1)) : ℕ) : ℝ) := by
      simp [← pow_add, Finset.sum_const, nsmul_eq_mul]
    exact hsum ▸ ((mul_le_mul_of_nonneg_left (by exact_mod_cast hp) (Nat.cast_nonneg _)).trans_eq
      (by
        push_cast
        ring))
  rw [hC]
  exact ((add_le_add (h1 ▸ mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.le_add_right _ _ : ((qC * 2 ^ (cMax + 1) : ℕ) : ℝ) ≤ (C : ℝ))
    (by positivity)) (hF.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_add_left _ _ :
        ((∑ j, qFSub j * 2 ^ ((cMax + 1) * (sF j + 1)) : ℕ) : ℝ) ≤ (C : ℝ))
      (by positivity))))).trans_eq (by ring)

private def mixedFriendlyCompileOp {S : StorageBackend} (E : LookupEmitter S)
    {qTab r nReg qF : ℕ} (env : Fin (4 * qTab + 1) → Fin r)
    (tableIdx : Fin qF → Fin qTab) (regMap : Fin nReg → Fin r) (scrE : Fin E.nScr → Fin r)
    {opsF : Fin qF → BitOp} {caps? : Fin qF → Option ℕ} :
    Op (extendBitOps .standard opsF caps?) nReg → Code .standard r
  | .const d v => .op (.const (regMap d) v)
  | .copy d s => .op (.copy (regMap d) (regMap s))
  | .load _ _ | .store _ _ => .skip
  | .alu (Sum.inl g) d args => .op (.alu g (regMap d) (regMap ∘ args))
  | .alu (Sum.inr u) d args =>
    let t := tableIdx u
    let lay (b : Fin 4) := env (Fin.castAdd 1 ⟨4 * t.val + b.val, by omega⟩)
    let fr := env (Fin.natAdd (4 * qTab) 0)
    .seq (E.emit lay fr (regMap (args ⟨0, by simp [extendBitOps]⟩))
      (regMap (args ⟨1, by simp [extendBitOps]⟩)) (regMap d) scrE)
      (clearMappedCode scrE)

private theorem mixedFriendlyCompileOp_not_readsWidth {S : StorageBackend} (E : LookupEmitter S)
    {qTab r nReg qF : ℕ} (env : Fin (4 * qTab + 1) → Fin r)
    (tableIdx : Fin qF → Fin qTab) (regMap : Fin nReg → Fin r) (scrE : Fin E.nScr → Fin r)
    {opsF : Fin qF → BitOp} (o : Op (extendBitOps .standard opsF (fun _ => none)) nReg)
    (ho : ¬o.ReadsWidth) :
    ¬(mixedFriendlyCompileOp E env tableIdx regMap scrE o).ReadsWidth := by
  cases o with
  | const | copy | load | store => exact id
  | alu f _ _ =>
    cases f with
    | inl g => simpa [mixedFriendlyCompileOp, Code.ReadsWidth, Op.ReadsWidth, extendBitOps,
      Basis.ReadsWidth] using ho
    | inr u => exact not_or.mpr ⟨E.not_readsWidth _ _ _ _ _ _, clearMappedCode_not_readsWidth _⟩

private theorem expandCode_storeFree {B B' : Basis} {r r' : ℕ}
    {compileOp : Op B r → Code B' r'} {liftReg : Fin r → Fin r'}
    (hOp : ∀ o, (compileOp o).StoreFree) (c : Code B r) :
    (expandCode compileOp liftReg c).StoreFree := by
  induction c with
  | skip | rand _ _ => trivial
  | op o => exact hOp o
  | seq _ _ ih₁ ih₂ | branch _ _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | loop _ _ ih | loopUntil _ _ ih => exact ih

private theorem mixedFriendlyCompileOp_storeFree {S : StorageBackend} (E : LookupEmitter S)
    (hE : ∀ {r'} lay fr rk rx dst scr, (E.emit (r := r') lay fr rk rx dst scr).StoreFree)
    {qTab r nReg qF : ℕ} (env : Fin (4 * qTab + 1) → Fin r)
    (tableIdx : Fin qF → Fin qTab) (regMap : Fin nReg → Fin r) (scrE : Fin E.nScr → Fin r)
    {opsF : Fin qF → BitOp} (o : Op (extendBitOps .standard opsF (fun _ => none)) nReg) :
    (mixedFriendlyCompileOp E env tableIdx regMap scrE o).StoreFree := by
  cases o with
  | const | copy | load | store => trivial
  | alu f _ _ =>
    cases f with
    | inl _ => trivial
    | inr _ => exact ⟨hE _ _ _ _ _ _, clearMappedCode_storeFree _⟩

private theorem scr_split_prop {r rMax E_nScr nReg : ℕ} (scr : Fin (rMax + E_nScr) → Fin r)
    (hle : nReg ≤ rMax) (hscr : Function.Injective scr) :
    Function.Injective (fun a : Fin nReg => scr ⟨a.val, by omega⟩) ∧
      Function.Injective (fun s : Fin E_nScr => scr ⟨rMax + s.val, by omega⟩) ∧
      ∀ (a : Fin nReg) (s : Fin E_nScr),
        scr ⟨a.val, by omega⟩ ≠ scr ⟨rMax + s.val, by omega⟩ :=
  ⟨fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (rMax + E_nScr) → ℕ) (hscr h)),
   fun _ _ h => Fin.ext (Nat.add_left_cancel
     (congrArg (Fin.val : Fin (rMax + E_nScr) → ℕ) (hscr h))),
   fun a _ h => absurd (congrArg (Fin.val : Fin (rMax + E_nScr) → ℕ) (hscr h))
     (Nat.ne_of_lt (a.isLt.trans_le (hle.trans (Nat.le_add_right _ _))))⟩

private theorem mixedFriendly_step_post {S : StorageBackend} (E : LookupEmitter S)
    {r nReg rMax qF : ℕ} (scr : Fin (rMax + E.nScr) → Fin r) (hle : nReg ≤ rMax)
    (srcLF srcXF : Fin nReg) {d₂ y_e y_c : Data r}
    (h2_0 : ∀ s : Fin E.nScr, d₂.regs (scr ⟨rMax + s.val, by omega⟩) = 0)
    (hscr_inj : Function.Injective scr)
    (u₀ : Fin qF) (opsF : Fin qF → BitOp) (d₀ : Fin nReg) (k₁ : ℕ) (x₁ : Fin (2 ^ k₁))
    (k₀ x₀ : ℕ) (z : Data nReg)
    (hym_e : y_e.mem = (z.extend (fun a : Fin nReg => scr ⟨a.val, by omega⟩)
      ((d₂.set (scr ⟨srcLF.val, by omega⟩) k₀).set (scr ⟨srcXF.val, by omega⟩) x₀)).mem)
    (hyd_e : y_e.regs (scr ⟨d₀.val, by omega⟩) = opsF u₀ k₁ x₁)
    (hypres_e : ∀ reg, reg ≠ scr ⟨d₀.val, by omega⟩ →
      (∀ s : Fin E.nScr, scr ⟨rMax + s.val, by omega⟩ ≠ reg) →
      y_e.regs reg = (z.extend (fun a : Fin nReg => scr ⟨a.val, by omega⟩)
        ((d₂.set (scr ⟨srcLF.val, by omega⟩) k₀).set (scr ⟨srcXF.val, by omega⟩) x₀)).regs reg)
    (hym_c : y_c.mem = y_e.mem)
    (hc_0 : ∀ s : Fin E.nScr, y_c.regs (scr ⟨rMax + s.val, by omega⟩) = 0)
    (hc_pres : ∀ reg, (∀ s : Fin E.nScr, scr ⟨rMax + s.val, by omega⟩ ≠ reg) →
      y_c.regs reg = y_e.regs reg) :
    let regMap (a : Fin nReg) : Fin r := scr ⟨a.val, by omega⟩
    let d₂' := (d₂.set (regMap srcLF) k₀).set (regMap srcXF) x₀
    y_c = (z.set d₀ (opsF u₀ k₁ x₁)).extend regMap d₂' := by
  intro regMap d₂'
  let scrE (s : Fin E.nScr) : Fin r := scr ⟨rMax + s.val, by omega⟩
  obtain ⟨hreg_inj, _, hdis_RS⟩ := scr_split_prop scr hle hscr_inj
  refine Data.ext (funext fun reg => ?_) (hym_c.trans hym_e)
  by_cases h : ∃ a, regMap a = reg
  · obtain ⟨a, rfl⟩ := h
    rw [hc_pres _ (fun s => (hdis_RS a s).symm), Data.extend_regs_of_eq hreg_inj _ _ _ _ rfl]
    rcases eq_or_ne a d₀ with rfl | had
    · simpa [Data.set] using hyd_e
    · rw [hypres_e _ (hreg_inj.ne had) (fun s => (hdis_RS a s).symm),
        Data.extend_regs_of_eq hreg_inj _ _ _ _ rfl, Data.set_regs, Function.update_of_ne had]
  · by_cases hs : ∃ s, scrE s = reg
    · obtain ⟨s, rfl⟩ := hs
      rw [hc_0 s, Data.extend_regs_of_forall_ne _ _ _ (fun a => hdis_RS a s)]
      wram_simp [d₂', scrE, fun a => (hdis_RS a s).symm, (hdis_RS srcXF s).symm,
        (hdis_RS srcLF s).symm, h2_0 s]
    · rw [hc_pres reg (fun s hs' => hs ⟨s, hs'⟩),
        hypres_e reg (fun h' => h ⟨d₀, h'.symm⟩) (fun s hs' => hs ⟨s, hs'⟩),
        Data.extend_regs_of_forall_ne z _ _ (fun a ha => h ⟨a, ha⟩),
        Data.extend_regs_of_forall_ne _ _ _ (fun a ha => h ⟨a, ha⟩)]

private theorem mixedFriendly_env_eq {S : StorageBackend} (E : LookupEmitter S)
    {qTab r w rMax nReg : ℕ} (bank : TableBank S qTab)
    (env : Fin (4 * qTab + 1) → Fin r) (scr : Fin (rMax + E.nScr) → Fin r) (hle : nReg ≤ rMax)
    (rk rx dst : Fin r) (srcLF srcXF : Fin nReg)
    (hdis : ∀ j, scr j ≠ rk ∧ scr j ≠ rx ∧ scr j ≠ dst ∧ ∀ u, scr j ≠ env u)
    (hok : bank.Ok w) {d d₂ : Data r} (henv : d.regs ∘ env = bank.env)
    (hpres12 : ∀ v', d₂.regs (env v') = d.regs (env v')) (t : Fin qTab) (z : Data nReg)
    (k₀ x₀ : ℕ) :
    let regMap (a : Fin nReg) : Fin r := scr ⟨a.val, by omega⟩
    let d₂' := (d₂.set (regMap srcLF) k₀).set (regMap srcXF) x₀
    let emb := fun u : Data nReg => u.extend regMap d₂'
    (∀ v', (emb z).regs (env v') = d.regs (env v')) ∧
      ((emb z).regs ∘ (fun b => env (Fin.castAdd 1 ⟨4 * t.val + b.val, by omega⟩)) =
        tableLayoutWords (bank.layouts t)) ∧
      TableLayout.Ok S.toStorageOps (bank.layouts t)
        ((emb z).regs (env (Fin.natAdd (4 * qTab) 0))) := by
  intro regMap d₂' emb
  have hdenv : ∀ v', (emb z).regs (env v') = d.regs (env v') := fun v' => by
    rw [Data.extend_regs_of_forall_ne z _ _ (fun a => (hdis ⟨a.val, by omega⟩).2.2.2 _)]
    dsimp only [d₂', Data.set, regMap]
    update_simp [(hdis ⟨srcXF.val, by omega⟩).2.2.2 v', (hdis ⟨srcLF.val, by omega⟩).2.2.2 v']
    exact hpres12 v'
  refine ⟨hdenv, funext fun b => by
      rw [Function.comp_apply, hdenv, ← Function.comp_apply (f := d.regs) (g := env), henv,
        bank.env_layout], by
    rw [hdenv, ← Function.comp_apply (f := d.regs) (g := env), henv, bank.env_end]
    exact (hok.2 t).2.1⟩

private theorem mixedFriendly_step {S : StorageBackend} (E : LookupEmitter S)
    {qTab r w rMax nReg qF capF : ℕ} (bank : TableBank S qTab)
    (env : Fin (4 * qTab + 1) → Fin r) (tableIdx : Fin qF → Fin qTab)
    (opsF : Fin qF → BitOp) (scr : Fin (rMax + E.nScr) → Fin r) (hle : nReg ≤ rMax)
    (rk rx dst : Fin r) (srcLF srcXF : Fin nReg) (hscr_inj : Function.Injective scr)
    (hdis : ∀ j, scr j ≠ rk ∧ scr j ≠ rx ∧ scr j ≠ dst ∧ ∀ u, scr j ≠ env u)
    (htab_ops : ∀ u, bank.ops (tableIdx u) = opsF u) (htab_cap : ∀ u, bank.caps (tableIdx u) = capF)
    (hok : bank.Ok w) {d : Data r} (hrep : bank.Rep d.mem) (hcapw : capF + 1 < w)
    (hd : d.Bounded w) (henv : d.regs ∘ env = bank.env)
    (d₂ : Data r) (hd2 : d₂.Bounded w)
    (hpres12 : ∀ v', d₂.regs (env v') = d.regs (env v'))
    (h2_0 : ∀ s : Fin E.nScr, d₂.regs (scr ⟨rMax + s.val, by omega⟩) = 0)
    {k : ℕ} {x : Fin (2 ^ k)} (hrk : d.regs rk = k) (hrx : d.regs rx = x.val) :
    let regMap (a : Fin nReg) : Fin r := scr ⟨a.val, by omega⟩
    let scrE (s : Fin E.nScr) : Fin r := scr ⟨rMax + s.val, by omega⟩
    let d₂' := (d₂.set (regMap srcLF) k).set (regMap srcXF) x.val
    let emb := fun u : Data nReg => u.extend regMap d₂'
    ∀ u₀ d₀ args z u, z.Bounded w ∧ z.mem = d.mem →
      (Op.alu (Sum.inr u₀) d₀ args :
        Op (extendBitOps .standard opsF (fun _ => some capF)) nReg).eval w z = some u →
      ∃ y, ExecBounded w bank.tableEnd
        (mixedFriendlyCompileOp E env tableIdx regMap scrE (caps? := fun _ => some capF)
          (.alu (Sum.inr u₀) d₀ args)) (emb z) y (max 1 (E.cost + E.nScr)) ∧
        y = emb u ∧ u.Bounded w ∧ u.mem = d.mem := by
  intro regMap scrE d₂' emb u₀ d₀ args z u hz heo
  obtain ⟨hreg_inj, hscrE_inj, hdis_RS⟩ := scr_split_prop scr hle hscr_inj
  have hstep_bd : u.Bounded w := (Exec.op heo).bounded hz.1
  obtain ⟨hkl, hk2, _, rfl⟩ := extendBitOps_aluInr_some heo
  obtain ⟨hdenv, hlay_e, hfr_ok⟩ := mixedFriendly_env_eq E bank env scr hle rk rx dst srcLF srcXF
    hdis hok henv hpres12 (tableIdx u₀) z k x.val
  obtain ⟨y_e, hy_e, hym_e, hyd_e, hypres_e⟩ := E.execBounded
    (fun b => env (Fin.castAdd 1 ⟨4 * (tableIdx u₀).val + b.val, by omega⟩))
    (env (Fin.natAdd (4 * qTab) 0)) (regMap (args ⟨0, by simp [extendBitOps]⟩))
    (regMap (args ⟨1, by simp [extendBitOps]⟩)) (regMap d₀) scrE (bank.layouts (tableIdx u₀))
    (bank.caps (tableIdx u₀)) (z.regs (args ⟨0, by simp [extendBitOps]⟩))
    ⟨z.regs (args ⟨1, by simp [extendBitOps]⟩), hk2⟩ (emb z) hscrE_inj
    (fun j => ⟨(hdis _).2.2.2 _, (hdis_RS _ j).symm, (hdis_RS _ j).symm, (hdis_RS _ j).symm,
      fun _ => (hdis _).2.2.2 _⟩)
    (Data.Bounded.extend hreg_inj hz.1 ((hd2.set (hrk ▸ hd.1 rk)).set (hrx ▸ hd.1 rx)))
    hlay_e (hok.2 (tableIdx u₀)).1 hfr_ok (hok.2 (tableIdx u₀)).2.2.1
    (htab_cap u₀ ▸ hcapw) (htab_cap u₀ ▸ hkl)
    (Data.extend_regs_of_eq hreg_inj z d₂' _ _ rfl) (Data.extend_regs_of_eq hreg_inj z d₂' _ _ rfl)
  obtain ⟨y_c, hy_c, hym_c, hc_0, hc_pres⟩ :=
    clearMappedCode_execBounded (w := w) (L := bank.tableEnd) scrE y_e
  have hyd_op : y_e.regs (scr ⟨d₀.val, by omega⟩) =
      opsF u₀ (z.regs (args ⟨0, by simp [extendBitOps]⟩))
        ⟨z.regs (args ⟨1, by simp [extendBitOps]⟩), hk2⟩ := by
    rw [hyd_e, ← htab_ops u₀]
    simpa [emb, hz.2] using hrep (tableIdx u₀) (z.regs (args ⟨0, by simp [extendBitOps]⟩))
      ⟨z.regs (args ⟨1, by simp [extendBitOps]⟩), hk2⟩ (htab_cap u₀ ▸ hkl)
  refine ⟨y_c, ?_, mixedFriendly_step_post E scr hle srcLF srcXF h2_0 hscr_inj u₀ opsF d₀
      (z.regs (args ⟨0, by simp [extendBitOps]⟩))
      ⟨z.regs (args ⟨1, by simp [extendBitOps]⟩), hk2⟩ k x.val z hym_e hyd_op
      hypres_e hym_c hc_0 hc_pres, hstep_bd, hz.2⟩
  dsimp only [mixedFriendlyCompileOp]
  rw [hdenv, ← Function.comp_apply (f := d.regs) (g := env), henv, bank.env_end] at hy_e
  exact (hy_e.seq hy_c).mono (Nat.le_max_right 1 _)

private theorem mixedFriendly_pre_eq {E_nScr r nReg rMax k : ℕ}
    (scr : Fin (rMax + E_nScr) → Fin r) (hle : nReg ≤ rMax) (hscr_inj : Function.Injective scr)
    (srcLF srcXF : Fin nReg) (d d₂ : Data r) (hm21 : d₂.mem = d.mem)
    (x : Fin (2 ^ k)) (h1_0 : ∀ a : Fin nReg, d₂.regs (scr ⟨a.val, by omega⟩) = 0) :
    let regMap (a : Fin nReg) : Fin r := scr ⟨a.val, by omega⟩
    let d₂' := (d₂.set (regMap srcLF) k).set (regMap srcXF) x.val
    let z₀ : Data nReg :=
      { regs := Function.update (Function.update (fun _ => 0) srcLF k) srcXF x.val, mem := d.mem }
    d₂' = z₀.extend regMap d₂' := by
  intro regMap d₂' z₀
  obtain ⟨hreg_inj, _, _⟩ := scr_split_prop scr hle hscr_inj
  refine Data.ext (funext fun reg => ?_) hm21
  by_cases h : ∃ a, regMap a = reg
  · obtain ⟨a, rfl⟩ := h
    rw [Data.extend_regs_of_eq hreg_inj _ _ _ _ rfl]
    have := h1_0 a
    dsimp only [d₂', z₀]
    simp only [Function.update_apply]
    grind [Function.Injective]
  · exact (Data.extend_regs_of_forall_ne z₀ d₂' reg (fun a ha => h ⟨a, ha⟩)).symm

private def mixedFriendlyBodyCode {S : StorageBackend} (E : LookupEmitter S)
    {qTab r' nReg qF : ℕ} (env : Fin (4 * qTab + 1) → Fin r') (tableIdx : Fin qF → Fin qTab)
    {opsF : Fin qF → BitOp} (regMap : Fin nReg → Fin r') (scrE : Fin E.nScr → Fin r')
    (rk rx dst : Fin r') (srcLF srcXF dstF : Fin nReg)
    (code : Code (extendBitOps .standard opsF (fun _ => none)) nReg) : Code .standard r' :=
  .seq (clearMappedCode regMap) (.seq (clearMappedCode scrE)
    (.seq (.op (.copy (regMap srcLF) rk)) (.seq (.op (.copy (regMap srcXF) rx))
      (.seq (expandCode (mixedFriendlyCompileOp E env tableIdx regMap scrE) regMap code)
        (.op (.copy dst (regMap dstF)))))))

private theorem mixedFriendly_execBounded {S : StorageBackend} (E : LookupEmitter S)
    {qTab r w rMax nReg qF capF T_run : ℕ} (bank : TableBank S qTab)
    (env : Fin (4 * qTab + 1) → Fin r) (tableIdx : Fin qF → Fin qTab)
    (opsF : Fin qF → BitOp) (scr : Fin (rMax + E.nScr) → Fin r) (hle : nReg ≤ rMax)
    (rk rx dst : Fin r) (srcLF srcXF dstF : Fin nReg)
    (code : Code (extendBitOps .standard opsF (fun _ => none)) nReg) (hreg : IsRegOnlyCode code)
    (hscr_inj : Function.Injective scr)
    (hdis : ∀ j, scr j ≠ rk ∧ scr j ≠ rx ∧ scr j ≠ dst ∧ ∀ u, scr j ≠ env u)
    (htab_ops : ∀ u, bank.ops (tableIdx u) = opsF u) (htab_cap : ∀ u, bank.caps (tableIdx u) = capF)
    (hok : bank.Ok w) {d : Data r} (hrep : bank.Rep d.mem) (hcapw : capF + 1 < w)
    (hd : d.Bounded w) (henv : d.regs ∘ env = bank.env)
    {k : ℕ} {x : Fin (2 ^ k)} (hrk : d.regs rk = k) (hrx : d.regs rx = x.val)
    {y₀ : Data nReg} (hy₀ : ExecWithin w (capBitOps capF code)
      { regs := Function.update (Function.update (fun _ => 0) srcLF k) srcXF x.val, mem := d.mem }
      y₀ T_run) :
    let regMap (a : Fin nReg) : Fin r := scr ⟨a.val, by omega⟩
    let scrE (s : Fin E.nScr) : Fin r := scr ⟨rMax + s.val, by omega⟩
    ∃ y, ExecBounded w bank.tableEnd
        (mixedFriendlyBodyCode E env tableIdx regMap scrE rk rx dst srcLF srcXF dstF code) d y
        (nReg + E.nScr + 3 + max 1 (E.cost + E.nScr) * T_run) ∧
      y.mem = d.mem ∧ y.regs dst = y₀.regs dstF ∧
      ∀ reg, reg ≠ dst → (∀ j, scr j ≠ reg) → y.regs reg = d.regs reg := by
  intro regMap scrE
  obtain ⟨hreg_inj, _, hdis_RS⟩ := scr_split_prop scr hle hscr_inj
  obtain ⟨d₁, hd₁, hm1, h1_0, hpres1⟩ :=
    clearMappedCode_execBounded (w := w) (L := bank.tableEnd) regMap d
  obtain ⟨d₂, hd₂, hm2, h2_0, hpres2⟩ :=
    clearMappedCode_execBounded (w := w) (L := bank.tableEnd) scrE d₁
  let d₂' := (d₂.set (regMap srcLF) k).set (regMap srcXF) x.val
  have hrk2 : d₂.regs rk = k :=
    (hpres2 rk fun s => (hdis _).1).trans ((hpres1 rk fun a => (hdis _).1).trans hrk)
  have hrx2 : (d₂.set (regMap srcLF) k).regs rx = x.val := by
    rw [Data.set_regs_of_ne (hdis _).2.1.symm, hpres2 rx fun s => (hdis _).2.1,
      hpres1 rx fun a => (hdis _).2.1, hrx]
  have hcp1 : ExecBounded (B := .standard) w bank.tableEnd (.op (.copy (regMap srcLF) rk)) d₂
      (d₂.set (regMap srcLF) k) 1 := hrk2 ▸ ExecBounded.copy
  have hcp2 : ExecBounded (B := .standard) w bank.tableEnd (.op (.copy (regMap srcXF) rx))
      (d₂.set (regMap srcLF) k) d₂' 1 := by
    dsimp only [d₂']
    exact hrx2 ▸ ExecBounded.copy
  let emb : Data nReg → Data r := fun u => u.extend regMap d₂'
  have hd₂'_eq := mixedFriendly_pre_eq scr hle hscr_inj srcLF srcXF d d₂ (hm2.trans hm1) x
    (fun a => (hpres2 _ (fun s => (hdis_RS a s).symm)).trans (h1_0 a))
  obtain ⟨y_b, hy_b, rfl, _, hy₀_mem⟩ := expandCode_extendBitOps_execBounded (lim := bank.tableEnd)
    (K := max 1 (E.cost + E.nScr)) regMap emb (fun z => z.Bounded w ∧ z.mem = d.mem)
    (mixedFriendlyCompileOp E env tableIdx regMap scrE (caps? := fun _ => some capF))
    (Nat.le_max_left 1 _)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun z a => Data.extend_regs_of_eq hreg_inj z d₂' a (regMap a) rfl)
    (fun z a v => Data.extend_set hreg_inj z d₂' a v)
    (fun _ _ _ ho hz heo => ⟨(Exec.op heo).bounded hz.1, (isRegOnlyOp_mem_eq ho heo).trans hz.2⟩)
    (mixedFriendly_step E bank env tableIdx opsF scr hle rk rx dst srcLF srcXF hscr_inj hdis
      htab_ops htab_cap hok hrep hcapw hd henv d₂ (hd₂.bounded (hd₁.bounded hd))
      (fun v' => (hpres2 _ (fun s => (hdis _).2.2.2 v')).trans
        (hpres1 _ (fun a => (hdis _).2.2.2 v'))) h2_0 hrk hrx)
    (isRegOnlyCode_allOps ((capBitOps_isRegOnly capF code).mpr hreg))
    ⟨pairData_bounded srcLF srcXF (hrk ▸ hd.1 rk) (hrx ▸ hd.1 rx) hd.2, rfl⟩
    (ExecBounded.of_execWithin_regOnly ((capBitOps_isRegOnly capF code).mpr hreg) hy₀)
  dsimp only [emb] at hy_b
  rw [expandCode_capBitOps (cF := mixedFriendlyCompileOp E env tableIdx regMap scrE)
    (cC := fun kMax =>
      mixedFriendlyCompileOp E env tableIdx regMap scrE (caps? := fun _ => some kMax))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) regMap capF code, ← hd₂'_eq] at hy_b
  refine ⟨(emb y₀).set dst ((emb y₀).regs (regMap dstF)),
    (hd₁.seq (hd₂.seq (hcp1.seq (hcp2.seq (hy_b.seq ExecBounded.copy))))).mono (by omega), hy₀_mem,
    by simpa [Data.set, emb] using Data.extend_regs_of_eq hreg_inj y₀ d₂' dstF (regMap dstF) rfl,
    fun reg hdst hj => ?_⟩
  rw [Data.set_regs, Function.update_of_ne hdst,
    Data.extend_regs_of_forall_ne y₀ d₂' reg (fun a h => hj ⟨a.val, by omega⟩ h)]
  wram_simp [d₂', regMap, (hj ⟨srcXF.val, by omega⟩).symm, (hj ⟨srcLF.val, by omega⟩).symm,
    hpres2 reg (fun s h => hj ⟨rMax + s.val, by omega⟩ h),
    hpres1 reg (fun a h => hj ⟨a.val, by omega⟩ h)]

/-- Mixed finite family pairing `LookupTableCompatible` (`compat`) and `LookupTableFriendly`
(`friendly`) bit operations for downstream lowering (`MixedOpFamily.exists_lowering`). -/
structure MixedOpFamily where
  /-- Number of compatible operations. -/
  qCompat : ℕ
  /-- Number of friendly operations. -/
  qFriendly : ℕ
  /-- Compatible bit operations (bounded at `Lc`). -/
  compat : Fin qCompat → BitOp
  /-- Friendly bit operations (bounded at `Lf`). -/
  friendly : Fin qFriendly → BitOp
  /-- Each `compat i` is `LookupTableCompatible`. -/
  compat_ok : ∀ i, LookupTableCompatible (compat i)
  /-- Each `friendly j` is `LookupTableFriendly`. -/
  friendly_ok : ∀ j, LookupTableFriendly (friendly j)

/-- Basis extending `B` with `F`'s compatible operations (capped at `capC?`) and friendly
operations (capped at `capF?`). -/
abbrev MixedOpFamily.toBasis (F : MixedOpFamily) (B : Basis := .standard)
    (capC? capF? : Option ℕ := none) : Basis :=
  extendBitOps B (Fin.addCases F.compat F.friendly)
    (Fin.addCases (fun _ => capC?) (fun _ => capF?))

/-- Tag a single uncapped `MixedOpFamily` operation with runtime caps `(Lc, Lf)`. -/
@[expose] def capMixedOp {F : MixedOpFamily} {B : Basis} {r : ℕ} (Lc Lf : ℕ) :
    Op (F.toBasis B none none) r → Op (F.toBasis B (some Lc) (some Lf)) r
  | .const d v => .const d v
  | .copy d s => .copy d s
  | .alu (.inl f) d args => .alu (.inl f) d args
  | .alu (.inr i) d args => .alu (.inr i) d args
  | .load d a => .load d a
  | .store a s => .store a s

/-- Tag uncapped `MixedOpFamily` `Code` over arbitrary base basis `B` with caps `(Lc, Lf)`. -/
@[expose] def capMixedCode {F : MixedOpFamily} {B : Basis} {r : ℕ} (Lc Lf : ℕ) :
    Code (F.toBasis B none none) r → Code (F.toBasis B (some Lc) (some Lf)) r :=
  _root_.Cslib.Program.Code.map (Sum.map (capMixedOp Lc Lf) id) id

/-- Bundled lowering output for a `MixedOpFamily` over a `StorageBackend S` with target friendly
exponent growth rate `ε`, containing sub-table parameters and an inline width-independent
emitter. -/
structure MixedLowering (F : MixedOpFamily) (S : StorageBackend) (ε : ℝ) where
  /-- Uniform word-width multiplier (`max (aMax * Lf) w₀ ≤ w`). -/
  aMax : ℕ
  /-- Number of lookup sub-tables in the lowered table bank. -/
  qTab : ℕ
  /-- Uniform compatibility exponent (`2 ≤ cMax`) covering every sub-table operation. -/
  cMax : ℕ
  /-- Number of scratch registers required by `emitOp`. -/
  nScr : ℕ
  /-- Upper bound on instructions executed per lowered op. -/
  K : ℕ
  /-- Additive word-width floor (`rSplit < w₀` and `slack t < w₀`). -/
  w₀ : ℕ
  /-- Divisor splitting friendly input widths `Lf` into `Lf / rSplit + slack t`. -/
  rSplit : ℕ
  /-- Bit operation implemented by each sub-table. -/
  subOps : Fin qTab → BitOp
  /-- Whether sub-table `t` corresponds to an original `F.compat` op (`true`) or a friendly
  sub-op (`false`). -/
  isCompat : Fin qTab → Bool
  /-- Per-table additive slack `< w₀` added to `Lf / rSplit` on friendly sub-tables. -/
  slack : Fin qTab → ℕ
  /-- Sub-table input-width cap as a function of compatible cap `Lc` and friendly cap `Lf`. -/
  subCap : ℕ → ℕ → Fin qTab → ℕ
  /-- Width-independent emitter compiling any op in `F` to standard Word-RAM code. -/
  emitOp : ∀ {r : ℕ}, (env : Fin (4 * qTab + 1) → Fin r) → Fin (F.qCompat + F.qFriendly) →
    Fin r → Fin r → Fin r → (Fin nScr → Fin r) → Code .standard r
  /-- Lower bound `1 ≤ aMax`. -/
  one_le_aMax : 1 ≤ aMax
  /-- Lower bound `2 ≤ cMax`. -/
  two_le_cMax : 2 ≤ cMax
  /-- Lower bound `1 ≤ K`. -/
  one_le_K : 1 ≤ K
  /-- Lower bound `1 ≤ rSplit`. -/
  one_le_rSplit : 1 ≤ rSplit
  /-- Split divisor stays strictly below the word-width floor `w₀`. -/
  rSplit_lt_w₀ : rSplit < w₀
  /-- Every friendly sub-table additive slack stays strictly below `w₀`. -/
  slack_lt_w₀ : ∀ t, slack t < w₀
  /-- Closed form of `subCap Lc Lf t` via `isCompat t`, `rSplit`, and `slack t`. -/
  subCap_eq : ∀ Lc Lf t, subCap Lc Lf t = if isCompat t then Lc else Lf / rSplit + slack t
  /-- Width sufficiency: `cMax * (subCap Lc Lf t + 1) < w` whenever `max (aMax * Lf) w₀ ≤ w` and
  `cMax * (Lc + 1) < w`. -/
  cMax_subCap_lt : ∀ Lc Lf w t, max (aMax * Lf) w₀ ≤ w → cMax * (Lc + 1) < w →
    cMax * (subCap Lc Lf t + 1) < w
  /-- Every sub-table operation is compatible at exponent `cMax`. -/
  subOps_compatible : ∀ t, CompatibleAt cMax (subOps t)
  /-- Combined table-size bound `C * (2 ^ ((cMax + 1) * Lc) + 2 ^ (ε * Lf))` over all sub-tables. -/
  size_bound : ∃ C : ℕ, ∀ Lc Lf,
    ((∑ t : Fin qTab, 2 ^ (subCap Lc Lf t + 1) * 2 ^ (cMax * (subCap Lc Lf t + 1)) : ℕ) : ℝ) ≤
      (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))
  /-- Emitted code never reads the machine word width `w`. -/
  not_readsWidth : ∀ {r} env i rk rx dst scr, ¬(emitOp (r := r) env i rk rx dst scr).ReadsWidth
  /-- Frontier-bounded execution contract for `emitOp` against any admissible `TableBank`. -/
  execBounded : ∀ {r w Lc Lf} (bank : TableBank S qTab) (env : Fin (4 * qTab + 1) → Fin r)
    (i : Fin (F.qCompat + F.qFriendly)) (rk rx dst : Fin r) (scr : Fin nScr → Fin r)
    (d : Data r) (v : ℕ), bank.ops = subOps → bank.caps = subCap Lc Lf → bank.Ok w →
    bank.Rep d.mem → max (aMax * Lf) w₀ ≤ w → Function.Injective scr →
    (∀ j, scr j ≠ rk ∧ scr j ≠ rx ∧ scr j ≠ dst ∧ ∀ u, scr j ≠ env u) → d.Bounded w →
    d.regs ∘ env = bank.env →
    (F.toBasis .standard (some Lc) (some Lf)).interp w (.inr i) ![d.regs rk, d.regs rx] =
      some v →
    ∃ y, ExecBounded w bank.tableEnd (emitOp env i rk rx dst scr) d y K ∧ y.mem = d.mem ∧
      y.regs dst = v ∧ ∀ reg, reg ≠ dst → (∀ j, scr j ≠ reg) → y.regs reg = d.regs reg

private structure MixedPlan (F : MixedOpFamily) where
  qF : Fin F.qFriendly → ℕ
  opsF : ∀ j, Fin (qF j) → BitOp
  sF : Fin F.qFriendly → ℕ
  nRegF : Fin F.qFriendly → ℕ
  srcLF : ∀ j, Fin (nRegF j)
  srcXF : ∀ j, Fin (nRegF j)
  dstF : ∀ j, Fin (nRegF j)
  codeF : ∀ j, Code (extendBitOps .standard (opsF j) (fun _ => none)) (nRegF j)
  rMax : ℕ
  hrMax : ∀ j, nRegF j ≤ rMax
  qTab : ℕ
  equiv : (Fin F.qCompat ⊕ Σ j : Fin F.qFriendly, Fin (qF j)) ≃ Fin qTab

private def mixedSubOps {F : MixedOpFamily} (P : MixedPlan F) : Fin P.qTab → BitOp :=
  fun t => Sum.elim F.compat (fun p => P.opsF p.1 p.2) (P.equiv.symm t)

private def mixedSubCap {F : MixedOpFamily} (P : MixedPlan F) (r Lc Lf : ℕ) : Fin P.qTab → ℕ :=
  fun t => Sum.elim (fun _ => Lc) (fun p => Lf / r + P.sF p.1) (P.equiv.symm t)

private def mixedEmitOp {S : StorageBackend} (E : LookupEmitter S) {F : MixedOpFamily}
    (P : MixedPlan F) {r' : ℕ} (env : Fin (4 * P.qTab + 1) → Fin r')
    (i : Fin (F.qCompat + F.qFriendly)) (rk rx dst : Fin r')
    (scr : Fin (P.rMax + E.nScr) → Fin r') : Code .standard r' :=
  if hi : i.val < F.qCompat then
    let t := P.equiv (.inl ⟨i.val, hi⟩)
    E.emit (fun b => env (Fin.castAdd 1 ⟨4 * t.val + b.val, by omega⟩))
      (env (Fin.natAdd (4 * P.qTab) 0)) rk rx dst (fun s => scr ⟨s.val, by omega⟩)
  else
    let j : Fin F.qFriendly :=
      ⟨i.val - F.qCompat, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hi) i.isLt⟩
    let regMap (a : Fin (P.nRegF j)) : Fin r' :=
      scr ⟨a.val, Nat.lt_add_right E.nScr (a.isLt.trans_le (P.hrMax j))⟩
    let scrE (s : Fin E.nScr) : Fin r' := scr ⟨P.rMax + s.val, by omega⟩
    mixedFriendlyBodyCode E env (fun u => P.equiv (.inr ⟨j, u⟩)) regMap scrE rk rx dst
      (P.srcLF j) (P.srcXF j) (P.dstF j) (P.codeF j)

private theorem mixedEmitOp_not_readsWidth {S : StorageBackend} (E : LookupEmitter S)
    {F : MixedOpFamily} (P : MixedPlan F) {r' : ℕ} (env : Fin (4 * P.qTab + 1) → Fin r')
    (i : Fin (F.qCompat + F.qFriendly)) (rk rx dst : Fin r')
    (scr : Fin (P.rMax + E.nScr) → Fin r') (hcodeF : ∀ j, ¬(P.codeF j).ReadsWidth) :
    ¬(mixedEmitOp E P env i rk rx dst scr).ReadsWidth := by
  dsimp only [mixedEmitOp, mixedFriendlyBodyCode]
  split_ifs with hi
  · exact E.not_readsWidth _ _ _ _ _ _
  · exact not_or.mpr ⟨clearMappedCode_not_readsWidth _, not_or.mpr
      ⟨clearMappedCode_not_readsWidth _, not_or.mpr ⟨id, not_or.mpr ⟨id, not_or.mpr
        ⟨expandCode_not_readsWidth (mixedFriendlyCompileOp_not_readsWidth E env _ _ _) (hcodeF _),
          id⟩⟩⟩⟩⟩

private theorem mixedEmitOp_storeFree {S : StorageBackend} (E : LookupEmitter S)
    (hE : ∀ {r'} lay fr rk rx dst scr, (E.emit (r := r') lay fr rk rx dst scr).StoreFree)
    {F : MixedOpFamily} (P : MixedPlan F) {r' : ℕ} (env : Fin (4 * P.qTab + 1) → Fin r')
    (i : Fin (F.qCompat + F.qFriendly)) (rk rx dst : Fin r')
    (scr : Fin (P.rMax + E.nScr) → Fin r') :
    (mixedEmitOp E P env i rk rx dst scr).StoreFree := by
  dsimp only [mixedEmitOp, mixedFriendlyBodyCode]
  split_ifs
  · exact hE _ _ _ _ _ _
  · exact ⟨clearMappedCode_storeFree _, clearMappedCode_storeFree _, trivial, trivial,
      expandCode_storeFree (mixedFriendlyCompileOp_storeFree E hE env _ _ _) _, trivial⟩

private theorem mixed_subCap_cMax_bound {F : MixedOpFamily} (P : MixedPlan F)
    {aMax cMax r w Lc Lf : ℕ} (haMax : 1 ≤ aMax) (h2c : 2 * cMax ≤ r)
    (hLc : cMax * (Lc + 1) < w) (hLf : aMax * Lf ≤ w)
    (hs : ∀ j, 2 * cMax * (P.sF j + 1) + 2 ≤ w) (t : Fin P.qTab) :
    cMax * (mixedSubCap P r Lc Lf t + 1) < w := by
  rcases h : P.equiv.symm t with _ | ⟨j, _⟩
  · simpa [mixedSubCap, h] using hLc
  · have := ((Nat.mul_le_mul_right (Lf / r) h2c).trans (Nat.mul_div_le Lf r))
    have := (Nat.le_mul_of_pos_left Lf haMax).trans hLf
    have := hs j
    simp only [mixedSubCap, h, Sum.elim_inr]
    nlinarith

private theorem mixed_emit_compat {S : StorageBackend} (E : LookupEmitter S) {F : MixedOpFamily}
    (P : MixedPlan F) {r r' w Lc Lf : ℕ} (bank : TableBank S P.qTab)
    (env : Fin (4 * P.qTab + 1) → Fin r') (i : Fin (F.qCompat + F.qFriendly))
    (hi : i.val < F.qCompat) (rk rx dst : Fin r') (scr : Fin (P.rMax + E.nScr) → Fin r')
    (d : Data r') (v : ℕ) (hops : bank.ops = mixedSubOps P)
    (hcaps : bank.caps = mixedSubCap P r Lc Lf) (hok : bank.Ok w) (hrep : bank.Rep d.mem)
    (hscr : Function.Injective scr)
    (hdis : ∀ j, scr j ≠ rk ∧ scr j ≠ rx ∧ scr j ≠ dst ∧ ∀ u, scr j ≠ env u)
    (hd : d.Bounded w) (henv : d.regs ∘ env = bank.env)
    (he : (F.toBasis .standard (some Lc) (some Lf)).interp w (.inr i) ![d.regs rk, d.regs rx] =
      some v) :
    ∃ y, ExecBounded w bank.tableEnd (mixedEmitOp E P env i rk rx dst scr) d y E.cost ∧
      y.mem = d.mem ∧ y.regs dst = v ∧
      ∀ reg, reg ≠ dst → (∀ j, scr j ≠ reg) → y.regs reg = d.regs reg := by
  have hi_eq : Fin.castAdd F.qFriendly ⟨i.val, hi⟩ = i := Fin.ext rfl
  let t := P.equiv (.inl ⟨i.val, hi⟩)
  obtain ⟨hc_le, hrx2, hv_eq⟩ := extendBitOps_interp_inr_eq_some.mp he
  have hkc : d.regs rk ≤ Lc := hc_le Lc (by rw [← hi_eq, Fin.addCases_left])
  have hlay_e : d.regs ∘ (fun b => env (Fin.castAdd 1 ⟨4 * t.val + b.val, by omega⟩)) =
      tableLayoutWords (bank.layouts t) := funext fun b => by
    rw [Function.comp_apply, ← Function.comp_apply (f := d.regs) (g := env), henv, bank.env_layout]
  have hfr_ok : TableLayout.Ok S.toStorageOps (bank.layouts t)
      (d.regs (env (Fin.natAdd (4 * _) 0))) := by
    rw [← Function.comp_apply (f := d.regs) (g := env), henv, bank.env_end]
    exact (hok.2 t).2.1
  obtain ⟨y, hy, hym, hyd, hyp⟩ := E.execBounded
    (fun b => env (Fin.castAdd 1 ⟨4 * t.val + b.val, by omega⟩))
    (env (Fin.natAdd (4 * _) 0)) rk rx dst (fun s => scr ⟨s.val, by omega⟩)
    (bank.layouts t) (bank.caps t) (d.regs rk) ⟨d.regs rx, hrx2⟩ d
    (fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (P.rMax + E.nScr) → ℕ) (hscr h)))
    (fun s => ⟨(hdis _).2.2.2 _, (hdis _).1, (hdis _).2.1, (hdis _).2.2.1,
      fun _ => (hdis _).2.2.2 _⟩) hd hlay_e (hok.2 t).1 hfr_ok (hok.2 t).2.2.1
    (hok.2 t).2.2.2 (by simpa [hcaps, mixedSubCap, t] using hkc) rfl rfl
  have hread := hrep t (d.regs rk) ⟨d.regs rx, hrx2⟩ (by simpa [hcaps, mixedSubCap, t] using hkc)
  have hv_compat : F.compat ⟨i.val, hi⟩ (d.regs rk) ⟨d.regs rx, hrx2⟩ = v := by
    rw [← hi_eq, Fin.addCases_left] at hv_eq
    exact hv_eq
  refine ⟨y, ?_, hym, (by simpa [hyd, hops, mixedSubOps, t, hv_compat] using hread),
    fun reg hdst hns => hyp reg hdst fun s => hns ⟨s.val, by omega⟩⟩
  rw [← Function.comp_apply (f := d.regs) (g := env), henv, bank.env_end] at hy
  simpa [mixedEmitOp, hi] using hy

private theorem mixed_emit_friendly {S : StorageBackend} (E : LookupEmitter S) {F : MixedOpFamily}
    (P : MixedPlan F) (aF TF w0F : Fin F.qFriendly → ℕ)
    (hsrcF : ∀ j, P.srcLF j ≠ P.srcXF j) (hregF : ∀ j, IsRegOnlyCode (P.codeF j))
    {r aMax cMax r' w Lc Lf : ℕ}
    (hrunF : ∀ j L w (x : Fin (2 ^ L)) (d : Data (P.nRegF j)),
      max (aF j * L) (w0F j) ≤ w → d.Bounded w → d.regs (P.srcLF j) = L →
      d.regs (P.srcXF j) = x.val →
      ∃ y, ExecWithin w (capBitOps (L / r + P.sF j) (P.codeF j)) d y (TF j) ∧
        y.regs (P.dstF j) = F.friendly j L x)
    (hc2 : 2 ≤ cMax) (h2c : 2 * cMax ≤ r) (haMax : ∀ j, aF j ≤ aMax) (haMax1 : 1 ≤ aMax)
    (bank : TableBank S P.qTab) (env : Fin (4 * P.qTab + 1) → Fin r')
    (i : Fin (F.qCompat + F.qFriendly)) (hni : ¬i.val < F.qCompat) (rk rx dst : Fin r')
    (scr : Fin (P.rMax + E.nScr) → Fin r') (d : Data r') (v : ℕ)
    (hops : bank.ops = mixedSubOps P) (hcaps : bank.caps = mixedSubCap P r Lc Lf)
    (hok : bank.Ok w) (hrep : bank.Rep d.mem)
    (haw : max (aMax * Lf) (max (Finset.univ.sup w0F)
      (2 * cMax * (Finset.univ.sup P.sF + 1) + 2)) ≤ w)
    (hscr : Function.Injective scr)
    (hdis : ∀ j, scr j ≠ rk ∧ scr j ≠ rx ∧ scr j ≠ dst ∧ ∀ u, scr j ≠ env u)
    (hd : d.Bounded w) (henv : d.regs ∘ env = bank.env)
    (he : (F.toBasis .standard (some Lc) (some Lf)).interp w (.inr i) ![d.regs rk, d.regs rx] =
      some v) :
    ∃ y, ExecBounded w bank.tableEnd (mixedEmitOp E P env i rk rx dst scr) d y
        (P.rMax + E.nScr + 3 + max 1 (E.cost + E.nScr) * Finset.univ.sup TF) ∧
      y.mem = d.mem ∧ y.regs dst = v ∧
      ∀ reg, reg ≠ dst → (∀ j, scr j ≠ reg) → y.regs reg = d.regs reg := by
  let j : Fin F.qFriendly :=
    ⟨i.val - F.qCompat, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hni) i.isLt⟩
  have hi_eq : Fin.natAdd F.qCompat j = i :=
    Fin.ext (by simp [j, Nat.add_sub_cancel' (Nat.not_lt.mp hni)])
  obtain ⟨hc_le, hrx2, hv_eq⟩ := extendBitOps_interp_inr_eq_some.mp he
  have hkf : d.regs rk ≤ Lf := hc_le Lf (by rw [← hi_eq, Fin.addCases_right])
  have hcF : Lf / r + P.sF j + 1 < w := by
    have := (Nat.mul_le_mul_right (Lf / r) h2c).trans (Nat.mul_div_le Lf r)
    have := (Nat.le_mul_of_pos_left Lf haMax1).trans ((le_max_left _ _).trans haw)
    have := Finset.le_sup (f := P.sF) (Finset.mem_univ j)
    have : 2 * cMax * (Finset.univ.sup P.sF + 1) + 2 ≤ w :=
      (le_max_right _ _).trans ((le_max_right _ _).trans haw)
    nlinarith
  let d₀ : Data (P.nRegF j) :=
    { regs := Function.update (Function.update (fun _ => 0) (P.srcLF j) (d.regs rk))
        (P.srcXF j) (d.regs rx), mem := d.mem }
  obtain ⟨y₀, hy₀, hy₀_dst⟩ := hrunF j (d.regs rk) w ⟨d.regs rx, hrx2⟩ d₀ (max_le
    ((Nat.mul_le_mul_left (aF j) hkf).trans
      ((Nat.mul_le_mul_right Lf (haMax j)).trans ((le_max_left _ _).trans haw)))
    ((Finset.le_sup (f := w0F) (Finset.mem_univ j)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans haw))))
    (pairData_bounded (P.srcLF j) (P.srcXF j) (hd.1 rk) (hd.1 rx) hd.2)
    (by simp [d₀, hsrcF j]) (by simp [d₀])
  have hy₀' := hy₀.mapSimulates (localCappedSim .standard (P.opsF j)
    (Nat.add_le_add_right (Nat.div_le_div_right hkf) (P.sF j)))
  rw [capBitOps_mapSimulates_capped] at hy₀'
  obtain ⟨y, hy, hym, hyd, hyp⟩ := mixedFriendly_execBounded E bank env
    (fun u => P.equiv (.inr ⟨j, u⟩)) (P.opsF j) (capF := Lf / r + P.sF j) scr (P.hrMax j)
    rk rx dst (P.srcLF j) (P.srcXF j) (P.dstF j) (P.codeF j) (hregF j) hscr hdis
    (fun _ => by simp [hops, mixedSubOps]) (fun _ => by simp [hcaps, mixedSubCap])
    hok hrep hcF hd henv (x := ⟨d.regs rx, hrx2⟩) rfl rfl hy₀'
  have hcost_f : P.nRegF j + E.nScr + 3 + max 1 (E.cost + E.nScr) * TF j ≤
      P.rMax + E.nScr + 3 + max 1 (E.cost + E.nScr) * Finset.univ.sup TF := by
    have := P.hrMax j
    have := Finset.le_sup (f := TF) (Finset.mem_univ j)
    gcongr
  have hv_friendly : F.friendly j (d.regs rk) ⟨d.regs rx, hrx2⟩ = v := by
    rw [← hi_eq] at hv_eq
    simpa using hv_eq
  refine ⟨y, ?_, hym, hyd.trans (hy₀_dst.trans hv_friendly), hyp⟩
  simpa [mixedEmitOp, hni] using hy.mono hcost_f

private theorem mixed_subOps_compatible {F : MixedOpFamily} (P : MixedPlan F)
    (cC : Fin F.qCompat → ℕ) (hcC : ∀ i, CompatibleAt (cC i) (F.compat i))
    (cFOp : ∀ j, Fin (P.qF j) → ℕ) (hcFOp : ∀ j u, CompatibleAt (cFOp j u) (P.opsF j u))
    (t : Fin P.qTab) :
    CompatibleAt (max 2 (max (Finset.univ.sup cC)
      (Finset.univ.sup fun j => Finset.univ.sup (cFOp j)))) (mixedSubOps P t) := by
  rcases h : P.equiv.symm t with i | ⟨j, u⟩
  · simpa [mixedSubOps, h] using (hcC i).mono
      ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_left _ _) |>.trans (le_max_right _ _))
  · simpa [mixedSubOps, h] using (hcFOp j u).mono ((Finset.le_sup (Finset.mem_univ u)).trans
      (Finset.le_sup (f := fun j => Finset.univ.sup (cFOp j)) (Finset.mem_univ j)) |>.trans
      (le_max_right _ _) |>.trans (le_max_right _ _))

private theorem mixed_slack_lt {qC qF qTab cMax : ℕ} (sF : Fin qF → ℕ) (qFSub : Fin qF → ℕ)
    (equiv : (Fin qC ⊕ Σ j : Fin qF, Fin (qFSub j)) ≃ Fin qTab) (hc2 : 2 ≤ cMax) (w₀ : ℕ)
    (hw0_s : 2 * cMax * (Finset.univ.sup sF + 1) + 2 ≤ w₀) (t : Fin qTab) :
    Sum.elim (fun _ => 0) (fun p : Σ j : Fin qF, Fin (qFSub j) => sF p.1) (equiv.symm t) < w₀ := by
  rcases h : equiv.symm t with _ | ⟨j, _⟩
  · simpa [Sum.elim_inl, h] using (by omega : 0 < w₀)
  · have := Finset.le_sup (f := sF) (Finset.mem_univ j)
    simp only [Sum.elim_inr]
    nlinarith

private theorem MixedOpFamily.exists_lowering_aux (F : MixedOpFamily) {S : StorageBackend}
    (E : LookupEmitter S) {ε : ℝ} (hε : 0 < ε) (aF : Fin F.qFriendly → ℕ)
    (qF : Fin F.qFriendly → ℕ) (opsF : ∀ j, Fin (qF j) → BitOp)
    (hopsF : ∀ j i, LookupTableCompatible (opsF j i))
    (hstepF : ∀ j r, 1 ≤ r → ∃ s T w₀ nReg, ∃ (srcL srcX dst : Fin nReg)
        (code : Code (extendBitOps .standard (opsF j) (fun _ => none)) nReg),
        srcL ≠ srcX ∧ IsRegOnlyCode code ∧ ¬code.ReadsWidth ∧
        ∀ L w (x : Fin (2 ^ L)) (d : Data nReg), max (aF j * L) w₀ ≤ w → d.Bounded w →
          d.regs srcL = L → d.regs srcX = x.val →
          ∃ y, ExecWithin w (capBitOps (L / r + s) code) d y T ∧ y.regs dst = F.friendly j L x) :
    ∃ L : MixedLowering F S ε, L.aMax = max 1 (Finset.univ.sup aF) ∧
      ((∀ {r} lay fr rk rx dst scr, (E.emit (r := r) lay fr rk rx dst scr).StoreFree) →
        ∀ {r} env i rk rx dst scr, (L.emitOp (r := r) env i rk rx dst scr).StoreFree) := by
  let aMax := max 1 (Finset.univ.sup aF)
  choose cC hcC using F.compat_ok
  choose cFOp hcFOp using hopsF
  let cMax := max 2 (max (Finset.univ.sup cC) (Finset.univ.sup fun j => Finset.univ.sup (cFOp j)))
  obtain ⟨r, hr1, h2c, hLr⟩ := mixed_div_bound cMax hε
  choose sF TF w0F nRegF srcLF srcXF dstF codeF hsrcF hregF hnwF hrunF using fun j => hstepF j r hr1
  let rMax := Finset.sup Finset.univ nRegF
  let qTab := Fintype.card (Fin F.qCompat ⊕ Σ j : Fin F.qFriendly, Fin (qF j))
  let equiv := Fintype.equivFin (Fin F.qCompat ⊕ Σ j : Fin F.qFriendly, Fin (qF j))
  let P : MixedPlan F := ⟨qF, opsF, sF, nRegF, srcLF, srcXF, dstF, codeF, rMax,
    fun j => Finset.le_sup (f := nRegF) (Finset.mem_univ j), qTab, equiv⟩
  let K := max 1 (max E.cost (rMax + E.nScr + 3 + max 1 (E.cost + E.nScr) * Finset.univ.sup TF))
  let w₀ := max (r + 1) (max (Finset.univ.sup w0F) (2 * cMax * (Finset.univ.sup sF + 1) + 2))
  let isCompat : Fin qTab → Bool := fun t => (equiv.symm t).isLeft
  let slack : Fin qTab → ℕ := fun t => Sum.elim (fun _ => 0) (fun p => sF p.1) (equiv.symm t)
  refine ⟨⟨aMax, qTab, cMax, rMax + E.nScr, K, w₀, r, mixedSubOps P, isCompat, slack,
    mixedSubCap P r, mixedEmitOp E P, le_max_left _ _, le_max_left _ _, le_max_left _ _, hr1,
    lt_of_lt_of_le (Nat.lt_succ_self r) (le_max_left _ _),
    mixed_slack_lt sF qF equiv (le_max_left _ _) w₀ ((le_max_right _ _).trans (le_max_right _ _)),
    fun _ _ t => by
      rcases h : equiv.symm t with _ | _ <;> simp [mixedSubCap, P, isCompat, slack, h],
    fun Lc Lf w t haw hcw => mixed_subCap_cMax_bound P (le_max_left _ _) h2c hcw
      ((le_max_left _ _).trans haw) (fun j => (Nat.add_le_add_right (Nat.mul_le_mul_left _
        (Nat.succ_le_succ (Finset.le_sup (Finset.mem_univ j)))) 2).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans haw)))) t,
    mixed_subOps_compatible P cC hcC cFOp hcFOp,
    friendly_exp_sum_bound sF qF equiv (mixedSubCap P r) (fun _ _ _ => by simp [mixedSubCap, P])
      (fun _ _ _ _ => by simp [mixedSubCap, P]) hLr,
    fun env i rk rx dst scr => mixedEmitOp_not_readsWidth E P env i rk rx dst scr hnwF,
    fun {r' w Lc Lf} bank env i rk rx dst scr d v hops hcaps hok hrep haw hscr hdis hd henv
        he => ?_⟩, rfl, fun hE {_} => mixedEmitOp_storeFree E hE P⟩
  by_cases hi : i.val < F.qCompat
  · obtain ⟨y, hy, hym, hyd, hyp⟩ := mixed_emit_compat E P bank env i hi rk rx dst
      scr d v hops hcaps hok hrep hscr hdis hd henv he
    exact ⟨y, hy.mono ((le_max_left _ _).trans (le_max_right _ _)), hym, hyd, hyp⟩
  · obtain ⟨y, hy, hym, hyd, hyp⟩ := mixed_emit_friendly E P aF TF w0F hsrcF hregF hrunF
      (le_max_left _ _) h2c (fun j => (Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _))
      (le_max_left _ _) bank env i hi rk rx dst scr d v hops hcaps hok hrep (max_le
        ((le_max_left _ _).trans haw) ((le_max_right _ _).trans ((le_max_right _ _).trans haw)))
      hscr hdis hd henv he
    exact ⟨y, hy.mono ((le_max_right _ _).trans (le_max_right _ _)), hym, hyd, hyp⟩

/-- Lowers a `MixedOpFamily` into bounded lookup tables (`subOps`, `subCap`) over `S` and a
width-independent emitter `emitOp` with table-size bound
`C * (2 ^ ((cMax + 1) * Lc) + 2 ^ (ε * Lf))`, bundled in `MixedLowering`. -/
theorem MixedOpFamily.exists_lowering (F : MixedOpFamily) (S : StorageBackend) {ε : ℝ}
    (hε : 0 < ε) : Nonempty (MixedLowering F S ε) := by
  choose aF _ qF opsF hopsF hstepF using F.friendly_ok
  obtain ⟨L, _, _⟩ :=
    F.exists_lowering_aux (Classical.choice S.exists_lookupEmitter) hε aF qF opsF hopsF hstepF
  exact ⟨L⟩

/-- Companion to `MixedOpFamily.exists_lowering` returning `L.aMax = 1` when every friendly op
satisfies `FullWordFriendly`, allowing exact `L = w`. -/
theorem MixedOpFamily.exists_lowering_widthOne (F : MixedOpFamily) (S : StorageBackend)
    (hfull : ∀ j, FullWordFriendly (F.friendly j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : MixedLowering F S ε, L.aMax = 1 := by
  choose qF opsF hopsF hstepF using hfull
  have haOne : max 1 (Finset.univ.sup (fun _ : Fin F.qFriendly => 1)) = 1 :=
    Nat.le_antisymm (max_le le_rfl (Finset.sup_le fun _ _ => le_rfl)) (le_max_left _ _)
  obtain ⟨L, ha, _⟩ := F.exists_lowering_aux (Classical.choice S.exists_lookupEmitter) hε
    (fun _ => 1) qF opsF hopsF (fun j r hr => by simpa [Nat.one_mul] using hstepF j r hr)
  exact ⟨L, ha.trans haOne⟩

/-- Lowers a `MixedOpFamily` over `StorageBackend.wordAligned` into a `MixedLowering` whose emitted
operation code contains no `Op.store`. -/
theorem MixedOpFamily.exists_lowering_wordAligned (F : MixedOpFamily) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : MixedLowering F StorageBackend.wordAligned ε,
      ∀ {r} env i rk rx dst scr, (L.emitOp (r := r) env i rk rx dst scr).StoreFree := by
  choose aF _ qF opsF hopsF hstepF using F.friendly_ok
  obtain ⟨L, _, hsf⟩ :=
    F.exists_lowering_aux LookupEmitter.wordAligned hε aF qF opsF hopsF hstepF
  exact ⟨L, hsf LookupEmitter.wordAligned_storeFree⟩

/-- Companion to `MixedOpFamily.exists_lowering_wordAligned` returning `L.aMax = 1` when every
friendly operation satisfies `FullWordFriendly`, allowing exact `L = w`. -/
theorem MixedOpFamily.exists_lowering_widthOne_wordAligned (F : MixedOpFamily)
    (hfull : ∀ j, FullWordFriendly (F.friendly j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : MixedLowering F StorageBackend.wordAligned ε, L.aMax = 1 ∧
      ∀ {r} env i rk rx dst scr, (L.emitOp (r := r) env i rk rx dst scr).StoreFree := by
  choose qF opsF hopsF hstepF using hfull
  have haOne : max 1 (Finset.univ.sup (fun _ : Fin F.qFriendly => 1)) = 1 :=
    Nat.le_antisymm (max_le le_rfl (Finset.sup_le fun _ _ => le_rfl)) (le_max_left _ _)
  obtain ⟨L, ha, hsf⟩ := F.exists_lowering_aux LookupEmitter.wordAligned hε
    (fun _ => 1) qF opsF hopsF (fun j r hr => by simpa [Nat.one_mul] using hstepF j r hr)
  exact ⟨L, ha.trans haOne, hsf LookupEmitter.wordAligned_storeFree⟩

/-- Bound `1 + 2 ^ ((min δ 1 / max Cw 1) * L)` by `3 * (max M 1) ^ δ` when `L ≤ logWidth Cw M`. -/
theorem two_pow_logWidth_rpow_le {L Cw M : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hL : L ≤ logWidth Cw M) :
    (1 : ℝ) + (2 : ℝ) ^ ((min δ 1 / (max Cw 1 : ℕ)) * (L : ℝ)) ≤
      3 * (max M 1 : ℝ) ^ δ := by
  let δ' := min δ 1
  let Cw' := max Cw 1
  have hCw' : (0 : ℝ) < (Cw' : ℝ) := by exact_mod_cast (by omega : 0 < Cw')
  have hδ'0 : 0 < δ' := lt_min hδ zero_lt_one
  have hM1 : (1 : ℝ) ≤ (max M 1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ max M 1)
  have hLw_log : (L : ℝ) ≤ (Cw' : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) := by
    exact_mod_cast hL.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  have hexp : (δ' / (Cw' : ℝ)) * (L : ℝ) ≤ δ' * ((Nat.log 2 M + 1 : ℕ) : ℝ) :=
    (mul_le_mul_of_nonneg_left hLw_log (by positivity)).trans_eq (by field_simp)
  have hlogM : (2 : ℝ) ^ (Nat.log 2 M + 1 : ℕ) ≤ 2 * (max M 1 : ℝ) := by
    exact_mod_cast (show 2 ^ (Nat.log 2 M + 1) ≤ 2 * max M 1 by
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · decide
      · rw [pow_succ']
        exact Nat.mul_le_mul_left 2 ((Nat.pow_log_le_self 2 hM.ne').trans (le_max_left _ _)))
  have hpow2 : (2 : ℝ) ^ ((δ' / (Cw' : ℝ)) * (L : ℝ)) ≤ 2 * (max M 1 : ℝ) ^ δ := by
    calc (2 : ℝ) ^ ((δ' / (Cw' : ℝ)) * (L : ℝ))
        ≤ (2 : ℝ) ^ (δ' * ((Nat.log 2 M + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = ((2 : ℝ) ^ (Nat.log 2 M + 1 : ℕ)) ^ δ' := by
          rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num), mul_comm]
      _ ≤ (2 * (max M 1 : ℝ)) ^ δ' := Real.rpow_le_rpow (by positivity) hlogM hδ'0.le
      _ = (2 : ℝ) ^ δ' * (max M 1 : ℝ) ^ δ' := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ 2 * (max M 1 : ℝ) ^ δ := mul_le_mul
          (by simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (min_le_right δ 1))
          (Real.rpow_le_rpow_of_exponent_le hM1 (min_le_left δ 1)) (by positivity) (by norm_num)
  have h1le : (1 : ℝ) ≤ (max M 1 : ℝ) ^ δ := Real.one_le_rpow hM1 hδ.le
  linarith

/-- Multiply `two_pow_logWidth_rpow_le` by a natural factor `C₀`. -/
theorem bound_of_logWidth {C₀ L Cw M x : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hL : L ≤ logWidth Cw M)
    (hx : (x : ℝ) ≤ (C₀ : ℝ) * (1 + (2 : ℝ) ^ ((min δ 1 / (max Cw 1 : ℕ)) * (L : ℝ)))) :
    (x : ℝ) ≤ ((3 * C₀ : ℕ) : ℝ) * (max M 1 : ℝ) ^ δ :=
  (hx.trans (mul_le_mul_of_nonneg_left (two_pow_logWidth_rpow_le hδ hL) (by positivity))).trans_eq
    (by
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      ring)

end Cslib.WordRAM.FourRussians

