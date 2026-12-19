/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module

-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.FourRussians.Compile
import CslibFrontier.Computability.WordRAM.BoundedAllocation
import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Computability.WordRAM.FourRussians.TableBuildReloc
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.Width

/-!
# Single-Table Runtime Materialization (`buildPrefixTableCode`)

Constructs one Four-Russians `prefixIndex` lookup table at runtime on the standard Word RAM
within certified frontier-bounded instruction counts.

## Main definitions

* `Cslib.WordRAM.FourRussians.buildPrefixTableCode`: fills `[tabBase, tabBase + 2 ^ (kMax + 1))`
  at runtime (storing `0` at unused offset `0` and `f k x` at `prefixIndex k x ≥ 1` via
  `relocateEvalCode`), and clears evaluation scratch using `zeroFillSliceCode`.

## Main results

* `Cslib.WordRAM.FourRussians.buildPrefixTableCode_not_readsWidth`,
  `Cslib.WordRAM.FourRussians.buildPrefixTableCode_execBounded`: width independence and
  frontier-bounded correctness of `buildPrefixTableCode` within
  `(6 * p.length + r_p + 56) * ((2 ^ (kMax + 1) - 1) * 2 ^ (cMax * (kMax + 1))) + 12`
  instructions.
-/

public section

namespace Cslib.WordRAM.FourRussians

attribute [local grind =] Cslib.WordRAM.Data.set_regs_of_eq Cslib.WordRAM.Data.set_regs_of_ne
  Cslib.WordRAM.Data.set_mem_apply Cslib.WordRAM.Data.write_regs_apply
  Cslib.WordRAM.Data.write_mem_of_eq Cslib.WordRAM.Data.write_mem_of_ne

/-! ## Single-Table Construction (`buildPrefixTableCode`) -/

private abbrev rOut (r_p : ℕ) : Fin (r_p + 16) := Fin.natAdd r_p 2
private abbrev rScrBase (r_p : ℕ) : Fin (r_p + 16) := Fin.natAdd r_p 3
private abbrev rAddr (r_p : ℕ) : Fin (r_p + 16) := Fin.natAdd r_p 4
private abbrev rTabBase (r_p : ℕ) : Fin (r_p + 16) := Fin.natAdd r_p 5
private abbrev rKMax (r_p : ℕ) : Fin (r_p + 16) := Fin.natAdd r_p 6
private abbrev rNum (r_p : ℕ) : Fin (r_p + 16) := Fin.natAdd r_p 7
private abbrev rScrLen (r_p : ℕ) : Fin (r_p + 16) := Fin.natAdd r_p 8
private abbrev rIdx (r_p : ℕ) : Fin (r_p + 16) := Fin.natAdd r_p 9
private abbrev rK (r_p : ℕ) : Fin (r_p + 16) := Fin.natAdd r_p 10
private abbrev rPow (r_p : ℕ) : Fin (r_p + 16) := Fin.natAdd r_p 11
private abbrev rNext (r_p : ℕ) : Fin (r_p + 16) := Fin.natAdd r_p 12
private abbrev rOne (r_p : ℕ) : Fin (r_p + 16) := Fin.natAdd r_p 13
private abbrev rIdxPlus (r_p : ℕ) : Fin (r_p + 16) := Fin.natAdd r_p 14
private abbrev rTwo (r_p : ℕ) : Fin (r_p + 16) := Fin.natAdd r_p 15

private def decodeKXInitCode (r_p : ℕ) : Code .standard (r_p + 16) :=
  .seq (.op (.const (rK r_p) 0))
    (.seq (.op (.const (rPow r_p) 1))
      (.seq (.op (.const (rNext r_p) 2))
        (.op (.bin .add (rIdxPlus r_p) (rIdx r_p) (rOne r_p)))))

private def decodeKXStepCode (r_p : ℕ) : Code .standard (r_p + 16) :=
  .seq (.op (.bin .add (rK r_p) (rK r_p) (rOne r_p)))
    (.seq (.op (.copy (rPow r_p) (rNext r_p)))
      (.op (.bin .mul (rNext r_p) (rNext r_p) (rTwo r_p))))

/-- Decode `idx ≥ 1` in `r_p + 9` into `(k, x)` in `(r_p + 10, r_p + 11)` with `2 ^ k + x = idx`
and `x < 2 ^ k`, overwriting `r_p + 12` and `r_p + 14` while preserving all registers below
`r_p + 10`, constants `r_p + 13`/`r_p + 15`, and memory. -/
private def decodeKXCode (r_p : ℕ) : Code .standard (r_p + 16) :=
  .seq (decodeKXInitCode r_p)
    (.seq (.loop (.lt (rNext r_p) (rIdxPlus r_p)) (decodeKXStepCode r_p))
      (.op (.bin .sub (rPow r_p) (rIdx r_p) (rPow r_p))))

/-- `decodeKXCode r_p` does not inspect the physical word width. -/
private theorem decodeKXCode_not_readsWidth (r_p : ℕ) : ¬(decodeKXCode r_p).ReadsWidth := by
  simp [decodeKXCode, decodeKXInitCode, decodeKXStepCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin]

private def writeInitCode (r_p : ℕ) : Code .standard (r_p + 16) :=
  .seq (.op (.store (rScrBase r_p) (rTwo r_p)))
    (.seq (writeAt (rAddr r_p) (rScrBase r_p) (rOne r_p) (rK r_p))
      (.seq (writeAt (rAddr r_p) (rAddr r_p) (rOne r_p) (rPow r_p))
        (.seq (.op (.const (rAddr r_p) 0))
          (clearRangeCode 0 (r_p + 3) (by omega)))))

private def storeZeroIncCode (r_p : ℕ) : Code .standard (r_p + 16) :=
  .seq (writeAt (rAddr r_p) (rTabBase r_p) (rIdx r_p) (rOut r_p))
    (.seq (.op (.const (rAddr r_p) 0))
      (.seq (zeroFillSliceCode (rScrBase r_p) (rScrLen r_p) (rPow r_p) (rNext r_p) (rOne r_p))
        (.op (.bin .add (rIdx r_p) (rIdx r_p) (rOne r_p)))))

private def buildPrefixEvalCode {r_p : ℕ} (p : Program .standard r_p) :
    Code .standard (r_p + 16) :=
  .seq (decodeKXCode r_p)
    (.seq (writeInitCode r_p) ((relocateEvalCode p).rename (Fin.castAdd 11)))

/-- Loop body building one entry `rIdx ≥ 1` (`r_p + 9`) of a prefix table using evaluator `p`. -/
private def buildPrefixEntryBody {r_p : ℕ} (p : Program .standard r_p) :
    Code .standard (r_p + 16) :=
  .seq (buildPrefixEvalCode p) (storeZeroIncCode r_p)

private def setupRegsCode (r_p cMax : ℕ) : Code .standard (r_p + 16) :=
  .seq (.op (.const (rAddr r_p) 0))
    (.seq (.op (.const (rOne r_p) 1))
      (.seq (.op (.const (rTwo r_p) 2))
        (.seq (.op (.bin .add (rK r_p) (rKMax r_p) (rOne r_p)))
          (.seq (.op (.bin .shiftLeft (rNum r_p) (rOne r_p) (rK r_p)))
            (.seq (.op (.const (rPow r_p) cMax))
              (.seq (.op (.bin .mul (rNext r_p) (rPow r_p) (rK r_p)))
                (.op (.bin .shiftLeft (rScrLen r_p) (rOne r_p) (rNext r_p)))))))))

private def buildPrefixSetupCode (r_p cMax : ℕ) : Code .standard (r_p + 16) :=
  .seq (setupRegsCode r_p cMax)
    (.seq (.op (.store (rTabBase r_p) (rAddr r_p)))
      (.op (.const (rIdx r_p) 1)))

/-- Construct one complete prefix table of size `2 ^ (kMax + 1)` at base register `r_p + 5`
using `kMax` in `r_p + 6` and zeroed scratch of size `2 ^ (cMax * (kMax + 1))` at base
register `r_p + 3`, writing `0` at unused offset `0` and leaving `r_p + 4` zeroed. -/
def buildPrefixTableCode {r_p : ℕ} (p : Program .standard r_p) (cMax : ℕ) :
    Code .standard (r_p + 16) :=
  .seq (buildPrefixSetupCode r_p cMax)
    (.loop (.lt (rIdx r_p) (rNum r_p)) (buildPrefixEntryBody p))

/-- `buildPrefixTableCode p cMax` does not inspect the physical word width when `p` does not. -/
theorem buildPrefixTableCode_not_readsWidth {r_p : ℕ} {p : Program .standard r_p} (cMax : ℕ)
    (hp : ¬p.ReadsWidth) : ¬(buildPrefixTableCode p cMax).ReadsWidth := by
  have hrel : ¬((relocateEvalCode p).rename (Fin.castAdd 11)).ReadsWidth := by
    simpa [Code.readsWidth_rename] using relocateEvalCode_not_readsWidth hp
  have hb : ¬(buildPrefixEntryBody p).ReadsWidth := by
    simp only [buildPrefixEntryBody, buildPrefixEvalCode, writeInitCode, storeZeroIncCode, writeAt,
      Code.ReadsWidth, Op.ReadsWidth, Op.bin, not_or]
    simp [decodeKXCode_not_readsWidth, hrel, clearRangeCode_not_readsWidth,
      zeroFillSliceCode_not_readsWidth]
  simp only [buildPrefixTableCode, buildPrefixSetupCode, setupRegsCode, Code.ReadsWidth,
    Op.ReadsWidth, Op.bin, not_or]
  simp [hb]

@[local grind =]
private def decodeKXState {r_p : ℕ} (idx i : ℕ) (x : Data (r_p + 16)) : Data (r_p + 16) :=
  (((x.set (rIdxPlus r_p) (idx + 1)).set (rK r_p) i).set
    (rPow r_p) (2 ^ i)).set (rNext r_p) (2 ^ (i + 1))

private theorem decodeKXState_regs {r_p idx i : ℕ} {x : Data (r_p + 16)} :
    (decodeKXState idx i x).regs (rK r_p) = i ∧
    (decodeKXState idx i x).regs (rPow r_p) = 2 ^ i ∧
    (decodeKXState idx i x).regs (rNext r_p) = 2 ^ (i + 1) ∧
    (decodeKXState idx i x).regs (rIdxPlus r_p) = idx + 1 ∧
    (decodeKXState idx i x).regs (rIdx r_p) = x.regs (rIdx r_p) ∧
    (decodeKXState idx i x).regs (rOne r_p) = x.regs (rOne r_p) ∧
    (decodeKXState idx i x).regs (rTwo r_p) = x.regs (rTwo r_p) := by
  wram_simp [decodeKXState]

private theorem decodeKXLoop_step {r_p w L idx kMax i : ℕ}
    (hfit : Fits w (2 ^ (kMax + 1))) {x : Data (r_p + 16)} (hxOne : x.regs (rOne r_p) = 1)
    (hxTwo : x.regs (rTwo r_p) = 2) (hlog_le : Nat.log 2 idx ≤ kMax) (hi_lt : i < Nat.log 2 idx) :
    ExecBounded w L (decodeKXStepCode r_p)
      (decodeKXState idx i x) (decodeKXState idx (i + 1) x) 3 := by
  have hpow2 : 2 ^ (i + 2) ≤ 2 ^ (kMax + 1) := Nat.pow_le_pow_right two_pos (by omega)
  have hfit_i1 : Fits w (i + 1) := (Nat.lt_two_pow_self : i + 1 < 2 ^ (i + 1)).trans_le
    ((Nat.pow_le_pow_right two_pos (by omega : i + 1 ≤ i + 2)).trans (hpow2.trans_lt hfit).le)
  have hfit_p2 : Fits w (2 ^ (i + 2)) := hpow2.trans_lt hfit
  have hstep : ∃ y, ExecWithin w (decodeKXStepCode r_p)
      (decodeKXState idx i x) y 3 ∧ y = decodeKXState idx (i + 1) x := by
    dsimp only [decodeKXStepCode]
    wram_exec [decodeKXState_regs, hxOne, hxTwo, pow_succ]
    exact Data.ext (funext fun reg => by grind) rfl
  obtain ⟨y, hy, rfl⟩ := hstep
  exact ExecBounded.of_execWithin_regOnly
    (by simp [decodeKXStepCode, IsRegOnlyCode, IsRegOnlyOp, Op.bin]) hy

/-- `decodeKXCode r_p` decodes `idx ≥ 1` in `r_p + 9` into `(k, x)` in `(r_p + 10, r_p + 11)`
with `2 ^ k + x = idx` and `x < 2 ^ k` within `5 * (kMax + 1) + 7` instructions, preserving
all registers below `r_p + 10`, constants `r_p + 13`/`r_p + 15`, and memory. -/
private theorem decodeKXCode_execBounded {r_p w L idx kMax : ℕ}
    (hfit : Fits w (2 ^ (kMax + 1))) (hidx1 : 1 ≤ idx)
    (hidx_lt : idx < 2 ^ (kMax + 1)) {x : Data (r_p + 16)}
    (hxIdx : x.regs (rIdx r_p) = idx) (hxOne : x.regs (rOne r_p) = 1)
    (hxTwo : x.regs (rTwo r_p) = 2) :
    let k := Nat.log 2 idx
    ∃ y, ExecBounded w L (decodeKXCode r_p) x y (5 * (kMax + 1) + 7) ∧
      k ≤ kMax ∧ idx - 2 ^ k < 2 ^ k ∧ 2 ^ k + (idx - 2 ^ k) = idx ∧
      y.regs (rK r_p) = k ∧ y.regs (rPow r_p) = idx - 2 ^ k ∧ y.mem = x.mem ∧
      ∀ reg : Fin (r_p + 16), reg.val < r_p + 10 ∨ reg.val = r_p + 13 ∨ reg.val = r_p + 15 →
        y.regs reg = x.regs reg := by
  let k := Nat.log 2 idx
  have h2k_le : 2 ^ k ≤ idx := Nat.pow_log_le_self 2 (by omega)
  have hlt_2k1 : idx < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) idx
  have hk_le : k ≤ kMax := Nat.lt_succ_iff.mp
    ((Nat.pow_lt_pow_iff_right one_lt_two).mp (lt_of_le_of_lt h2k_le hidx_lt))
  have h2 : Fits w 2 := (Nat.pow_le_pow_right two_pos (by omega : 1 ≤ kMax + 1)).trans_lt hfit
  have h1 : Fits w 1 := lt_trans (by decide : 1 < 2) h2
  have hidx1_fit : Fits w (idx + 1) := (Nat.succ_le_of_lt hidx_lt).trans_lt hfit
  have hpre : ∃ s0, ExecWithin w (decodeKXInitCode r_p) x s0 4 ∧ s0 = decodeKXState idx 0 x := by
    dsimp only [decodeKXInitCode]
    wram_exec [hxIdx, hxOne]
    exact Data.ext (funext fun reg => by grind) rfl
  obtain ⟨s0, hs0, rfl⟩ := hpre
  have hloop := ExecBounded.loop (L := L) (xs := fun i => decodeKXState idx i x) (k := k) (T := 3)
    (cond := .lt (rNext r_p) (rIdxPlus r_p))
    (fun i hi => by
      simpa [Cond.Holds, decodeKXState_regs] using
        lt_of_le_of_lt ((Nat.pow_le_pow_right two_pos hi).trans h2k_le) (Nat.lt_succ_self idx))
    (by simpa [Cond.Holds, decodeKXState_regs] using show ¬2 ^ (k + 1) < idx + 1 by omega)
    (fun i hi => decodeKXLoop_step hfit hxOne hxTwo hk_le hi)
  have hs5 : ExecBounded w L (.op (.bin .sub (rPow r_p) (rIdx r_p) (rPow r_p)))
      (decodeKXState idx k x) ((decodeKXState idx k x).set (rPow r_p) (idx - 2 ^ k)) 1 := by
    apply ExecBounded.of_execWithin_regOnly (by simp [IsRegOnlyCode, IsRegOnlyOp, Op.bin])
    have : Fits w (idx - 2 ^ k) := (Nat.sub_le idx (2 ^ k)).trans_lt (hidx_lt.trans hfit)
    wram_exec [decodeKXState_regs, hxIdx]
  have h5k := Nat.mul_le_mul_left 5 hk_le
  have hseq : ExecBounded w L (decodeKXCode r_p) x
      ((decodeKXState idx k x).set (rPow r_p) (idx - 2 ^ k)) (5 * (kMax + 1) + 7) :=
    ((ExecBounded.of_execWithin_regOnly (L := L)
      (by simp [decodeKXInitCode, IsRegOnlyCode, IsRegOnlyOp, Op.bin]) hs0).seq
      (hloop.seq hs5)).mono (by omega)
  have hlt_2k1' : idx < 2 ^ k + 2 ^ k := two_mul (2 ^ k) ▸ pow_succ' 2 k ▸ hlt_2k1
  dsimp only [k] at h2k_le hlt_2k1'
  refine ⟨_, hseq, hk_le, by omega, by omega, by grind, by grind, rfl, fun reg hreg => by grind⟩

private structure PrefixEntryInv {r_p : ℕ} (tabBase scrBase kMax cMax : ℕ) (f : BitOp)
    (initMem : ℕ → ℕ) (idx : ℕ) (x : Data (r_p + 16)) : Prop where
  scrBaseEq : x.regs (rScrBase r_p) = scrBase
  addrZero : x.regs (rAddr r_p) = 0
  tabBaseEq : x.regs (rTabBase r_p) = tabBase
  kMaxEq : x.regs (rKMax r_p) = kMax
  numEq : x.regs (rNum r_p) = 2 ^ (kMax + 1)
  scrLenEq : x.regs (rScrLen r_p) = 2 ^ (cMax * (kMax + 1))
  idxEq : x.regs (rIdx r_p) = idx
  oneEq : x.regs (rOne r_p) = 1
  twoEq : x.regs (rTwo r_p) = 2
  memZero0 : x.mem tabBase = 0
  pref : ∀ k (x₀ : Fin (2 ^ k)), k ≤ kMax → prefixIndex k x₀.val < idx →
    x.mem (tabBase + prefixIndex k x₀.val) = f k x₀
  scrZero : ∀ a, scrBase ≤ a → a < scrBase + 2 ^ (cMax * (kMax + 1)) → x.mem a = 0
  outsideMem : ∀ a, ¬(tabBase ≤ a ∧ a < tabBase + 2 ^ (kMax + 1)) →
    ¬(scrBase ≤ a ∧ a < scrBase + 2 ^ (cMax * (kMax + 1))) → x.mem a = initMem a

private theorem writeAt_step {r w L : ℕ} {tmp ptr idx src : Fin r} {x : Data r}
    {base val : ℕ} (hs : src ≠ tmp) (hptr : x.regs ptr + x.regs idx = base)
    (hx_src : x.regs src = val) (hlt : base < L) (hfit : Fits w base) :
    ExecBounded w L (writeAt tmp ptr idx src) x ((x.set tmp base).write base val) 2 :=
  hptr ▸ hx_src ▸ writeAt_execBounded hs (hptr ▸ hlt) (hptr ▸ hfit)

private theorem writeInitCode_execBounded {r_p w L scrBase cMax kMax k xVal : ℕ}
    (htop_scr : scrBase + 2 ^ (cMax * (kMax + 1)) ≤ 2 ^ w)
    (hle_scr : scrBase + 2 ^ (cMax * (kMax + 1)) ≤ L) (hc2 : 2 ≤ cMax)
    (hk_le : k ≤ kMax) {y₁ : Data (r_p + 16)} (hy3 : y₁.regs (rScrBase r_p) = scrBase)
    (hy4 : y₁.regs (rAddr r_p) = 0) (hy10 : y₁.regs (rK r_p) = k)
    (hy11 : y₁.regs (rPow r_p) = xVal) (hy13 : y₁.regs (rOne r_p) = 1)
    (hy15 : y₁.regs (rTwo r_p) = 2)
    (hzero : ∀ a, scrBase ≤ a → a < scrBase + 2 ^ (cMax * (kMax + 1)) → y₁.mem a = 0) :
    ∃ z, ExecBounded w L (writeInitCode r_p) y₁ z (r_p + 9) ∧
      (∀ a, a < 2 ^ (cMax * (k + 1)) →
        z.mem (scrBase + a) = (Data.init (r := r_p) [k, xVal]).mem a) ∧
      (∀ a, a < scrBase ∨ scrBase + 2 ^ (cMax * (kMax + 1)) ≤ a → z.mem a = y₁.mem a) ∧
      (∀ i : Fin (r_p + 3), z.regs (Fin.castAdd 13 i) = 0) ∧
      z.regs (rScrBase r_p) = scrBase ∧ z.regs (rAddr r_p) = 0 ∧
      ∀ j : Fin 16, 5 ≤ j.val → z.regs (Fin.natAdd r_p j) = y₁.regs (Fin.natAdd r_p j) := by
  have hinj_add := Fin.natAdd_injective 16 r_p
  have h4_le : 4 ≤ 2 ^ (cMax * (kMax + 1)) :=
    (by decide : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right two_pos (by nlinarith)
  have hs0 : ExecBounded (B := .standard) w L (.op (.store (rScrBase r_p) (rTwo r_p)))
      y₁ (y₁.write scrBase 2) 1 :=
    hy3 ▸ hy15 ▸ .store (by grind)
  let s1 := y₁.write scrBase 2
  have hs12 : ExecBounded w L (writeAt (rAddr r_p) (rScrBase r_p) (rOne r_p) (rK r_p)) s1
      ((s1.set (rAddr r_p) (scrBase + 1)).write (scrBase + 1) k) 2 :=
    writeAt_step (hinj_add.ne (by decide)) (by wram_simp [s1, hy3, hy13])
      hy10 (by omega)
      ((by omega : scrBase + 1 < scrBase + 2 ^ (cMax * (kMax + 1))).trans_le htop_scr)
  let s2 := (s1.set (rAddr r_p) (scrBase + 1)).write (scrBase + 1) k
  have hs34 : ExecBounded w L (writeAt (rAddr r_p) (rAddr r_p) (rOne r_p) (rPow r_p)) s2
      ((s2.set (rAddr r_p) (scrBase + 2)).write (scrBase + 2) xVal) 2 :=
    writeAt_step (hinj_add.ne (by decide)) (by wram_simp [s2, s1, hy13])
      (by wram_simp [s2, s1, hy11]) (by omega)
      ((by omega : scrBase + 2 < scrBase + 2 ^ (cMax * (kMax + 1))).trans_le htop_scr)
  let s5 := ((s2.set (rAddr r_p) (scrBase + 2)).write (scrBase + 2) xVal).set (rAddr r_p) 0
  have hs5_regs : s5.regs = y₁.regs := funext fun reg => by
    dsimp only [s5, s2, s1]
    grind
  obtain ⟨z, hz, hzm, hz_pres, hz_zero⟩ :=
    clearRangeCode_execBounded (B := .standard) (w := w) (L := L) 0 (r_p + 3) (by omega) s5
  have hmem5 : z.mem = Function.update (Function.update (Function.update y₁.mem scrBase 2)
      (scrBase + 1) k) (scrBase + 2) xVal := hzm
  obtain ⟨hinit, _, hout⟩ := initPairMem_eq (r_p := r_p) hmem5 hzero (by omega)
  have hk_pow : 2 ^ (cMax * (k + 1)) ≤ 2 ^ (cMax * (kMax + 1)) :=
    Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (by omega))
  exact ⟨z, (hs0.seq (hs12.seq (hs34.seq ((ExecBounded.const (fits_zero w)).seq hz)))).mono
      (by omega), fun a ha => hinit a (by omega), fun a ha => hout a ha,
    fun i => hz_zero (Fin.castAdd 13 i) (Nat.zero_le _) (by simp),
    (hz_pres (rScrBase r_p) (Or.inr (by simp))).trans (hs5_regs ▸ hy3),
    (hz_pres (rAddr r_p) (Or.inr (by simp))).trans (hs5_regs ▸ hy4),
    fun j hj => (hz_pres (Fin.natAdd r_p j) (Or.inr (by grind))).trans (hs5_regs ▸ rfl)⟩

private theorem buildPrefixEntry_eval_zIn {r_p scrBase k x : ℕ} {z : Data (r_p + 16)}
    (hz_low : ∀ i : Fin (r_p + 3), z.regs (Fin.castAdd 13 i) = 0)
    (hz_3 : z.regs (rScrBase r_p) = scrBase) (hz_4 : z.regs (rAddr r_p) = 0) :
    z.regs ∘ Fin.castAdd 11 =
      { embedData ![scrBase, 0] (embedData ![0, 0, 0] (Data.init (r := r_p) [k, x]))
        with mem := z.mem }.regs := by
  ext j
  refine Fin.addCases (m := r_p + 3) (n := 2) (fun a => ?_) (fun b => ?_) j
  · rw [Function.comp_apply, show Fin.castAdd 11 (Fin.castAdd 2 a) = Fin.castAdd 13 a from rfl,
      hz_low a, embedData_regs_castAdd]
    refine Fin.addCases (fun i => by simp [embedData_regs_castAdd, Data.init]) (fun u => by
      rw [embedData_regs_natAdd]
      fin_cases u <;> rfl) a
  · rw [Function.comp_apply, embedData_regs_natAdd,
      show Fin.castAdd 11 (Fin.natAdd (r_p + 3) b) =
          Fin.natAdd r_p (⟨3 + b.val, by have := b.isLt; omega⟩ : Fin 16) from
        Fin.ext (by simp [Nat.add_assoc])]
    fin_cases b
    · simpa [rScrBase] using hz_3
    · simpa [rAddr] using hz_4

private theorem buildPrefixEntry_eval {r_p w L scrBase cMax kMax idx : ℕ}
    {p : Program .standard r_p} {f : BitOp} (hp : ¬p.ReadsWidth) (hc2 : 2 ≤ cMax)
    (hlen : p.length ≤ 2 ^ w) (hfit_num : Fits w (2 ^ (kMax + 1)))
    (htop_scr : scrBase + 2 ^ (cMax * (kMax + 1)) ≤ 2 ^ w)
    (hle_scr : scrBase + 2 ^ (cMax * (kMax + 1)) ≤ L)
    (heval : ∀ k (x : Fin (2 ^ k)), k ≤ kMax →
      ∃ t ≤ 2 ^ (cMax * (k + 1)), Executes (cMax * (k + 1)) p (.init [k, x.val]) (f k x) t)
    (hidx1 : 1 ≤ idx) (hidx_lt : idx < 2 ^ (kMax + 1)) {s1 : Data (r_p + 16)}
    (hs3 : s1.regs (rScrBase r_p) = scrBase) (hs4 : s1.regs (rAddr r_p) = 0)
    (hs9 : s1.regs (rIdx r_p) = idx) (hs13 : s1.regs (rOne r_p) = 1)
    (hs15 : s1.regs (rTwo r_p) = 2)
    (hzero : ∀ a, scrBase ≤ a → a < scrBase + 2 ^ (cMax * (kMax + 1)) → s1.mem a = 0) :
    let k := Nat.log 2 idx
    let xFin : Fin (2 ^ k) := ⟨idx - 2 ^ k, Nat.sub_lt_left_of_lt_add
      (Nat.pow_log_le_self 2 (by omega))
      (by rw [← two_mul, ← pow_succ']; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) idx)⟩
    ∃ w1, ExecBounded w L (buildPrefixEvalCode p) s1 w1
        (5 * (kMax + 1) + 7 + (r_p + 9) +
          3 * ((2 * p.length + 6) * 2 ^ (cMax * (kMax + 1)))) ∧
      w1.regs (rOut r_p) = f k xFin ∧ w1.regs (rScrBase r_p) = scrBase ∧
      w1.regs (rAddr r_p) = 0 ∧
      (∀ a, a < scrBase ∨ scrBase + 2 ^ (cMax * (kMax + 1)) ≤ a → w1.mem a = s1.mem a) ∧
      (∀ j : Fin 16, (5 ≤ j.val ∧ j.val ≤ 9) ∨ j.val = 13 ∨ j.val = 15 →
        w1.regs (Fin.natAdd r_p j) = s1.regs (Fin.natAdd r_p j)) := by
  have hw1 : 1 ≤ w := Nat.pos_of_ne_zero fun h => by
    simp [h, Fits] at hfit_num
  obtain ⟨y1, hy1, hk_le, hx_lt, _, hy1_k, hy1_x, hy1_mem, hy1_pres⟩ :=
    decodeKXCode_execBounded (L := L) hfit_num hidx1 hidx_lt hs9 hs13 hs15
  let k := Nat.log 2 idx
  let xFin : Fin (2 ^ k) := ⟨idx - 2 ^ k, hx_lt⟩
  obtain ⟨z, hz, hz_in, hz_out, hz_low, hz_3, hz_4, hz_high⟩ :=
    writeInitCode_execBounded htop_scr hle_scr hc2 hk_le
      ((hy1_pres _ (Or.inl (by simp))).trans hs3)
      ((hy1_pres _ (Or.inl (by simp))).trans hs4) hy1_k hy1_x
      ((hy1_pres _ (Or.inr (Or.inl (by simp)))).trans hs13)
      ((hy1_pres _ (Or.inr (Or.inr (by simp)))).trans hs15)
      (fun a ha1 ha2 => hy1_mem.symm ▸ hzero a ha1 ha2)
  obtain ⟨tEval, htEval, hexEval⟩ := heval k xFin hk_le
  have hscr_le : scrBase + 2 ^ (cMax * (k + 1)) ≤ scrBase + 2 ^ (cMax * (kMax + 1)) :=
    Nat.add_le_add_left (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left cMax (by omega))) _
  obtain ⟨uRel, huRel, hu_out, hu_val, hu_scr, hu_addr, _⟩ := relocateEvalCode_execBounded hp hw1
    hlen (hscr_le.trans hle_scr) (hscr_le.trans htop_scr) (initPair_bounded hc2 hx_lt) z.mem
    hz_in hexEval
  have hinj : Function.Injective (Fin.castAdd 11 : Fin (r_p + 5) → Fin (r_p + 16)) :=
    Fin.castAdd_injective (r_p + 5) 11
  have hcomap : z.comap (Fin.castAdd 11) =
      { embedData ![scrBase, 0] (embedData ![0, 0, 0] (Data.init (r := r_p) [k, xFin.val]))
        with mem := z.mem } :=
    Data.ext (buildPrefixEntry_eval_zIn hz_low hz_3 hz_4) rfl
  let w1 := uRel.extend (Fin.castAdd 11) z
  have hw1_ex : ExecBounded w L ((relocateEvalCode p).rename (Fin.castAdd 11)) z w1 _ :=
    (hcomap ▸ huRel).rename hinj
  have hw1_regs : w1.regs ∘ Fin.castAdd 11 = uRel.regs :=
    congrArg Data.regs (Data.comap_extend hinj uRel z)
  have hw1_mem : w1.mem = uRel.mem := Data.extend_mem (Fin.castAdd 11) uRel z
  have hte : tEval ≤ 2 ^ (cMax * (kMax + 1)) :=
    htEval.trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (by omega)))
  have hpow : 2 ^ (cMax * (k + 1)) ≤ 2 ^ (cMax * (kMax + 1)) :=
    Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (by omega))
  refine ⟨w1, (hy1.seq (hz.seq hw1_ex)).mono (by nlinarith),
    (congrFun hw1_regs ⟨r_p + 2, by omega⟩).trans hu_val,
    (congrFun hw1_regs ⟨r_p + 3, by omega⟩).trans hu_scr,
    (congrFun hw1_regs ⟨r_p + 4, by omega⟩).trans hu_addr,
    fun a ha => by rw [hw1_mem, hu_out a (by omega), hz_out a ha, hy1_mem],
    fun j hj => (Data.extend_regs_of_forall_ne uRel z _ fun i => Fin.ne_of_val_ne (by grind)).trans
      ((hz_high j (by omega)).trans (hy1_pres _ (by grind)))⟩

private theorem storeZeroIncCode_execBounded {r_p w L tabBase scrBase kMax cMax idx val : ℕ}
    (hw1 : 1 ≤ w) (hw0_le : cMax * (kMax + 1) < w) (hfit_num : Fits w (2 ^ (kMax + 1)))
    (htop_tab : tabBase + 2 ^ (kMax + 1) ≤ 2 ^ w) (hle_tab : tabBase + 2 ^ (kMax + 1) ≤ L)
    (htop_scr : scrBase + 2 ^ (cMax * (kMax + 1)) ≤ 2 ^ w)
    (hle_scr : scrBase + 2 ^ (cMax * (kMax + 1)) ≤ L)
    (hdis : tabBase + 2 ^ (kMax + 1) ≤ scrBase ∨ scrBase + 2 ^ (cMax * (kMax + 1)) ≤ tabBase)
    (hidx_lt : idx < 2 ^ (kMax + 1)) {w1 : Data (r_p + 16)}
    (hw_out : w1.regs (rOut r_p) = val) (hw_scr : w1.regs (rScrBase r_p) = scrBase)
    (hw_addr : w1.regs (rAddr r_p) = 0) (hw_tab : w1.regs (rTabBase r_p) = tabBase)
    (hw_scrLen : w1.regs (rScrLen r_p) = 2 ^ (cMax * (kMax + 1)))
    (hw_idx : w1.regs (rIdx r_p) = idx) (hw_one : w1.regs (rOne r_p) = 1) :
    ∃ y, ExecBounded w L (storeZeroIncCode r_p) w1 y (6 * 2 ^ (cMax * (kMax + 1)) + 9) ∧
      y.mem (tabBase + idx) = val ∧
      (∀ a, scrBase ≤ a → a < scrBase + 2 ^ (cMax * (kMax + 1)) → y.mem a = 0) ∧
      (∀ a, a ≠ tabBase + idx → ¬(scrBase ≤ a ∧ a < scrBase + 2 ^ (cMax * (kMax + 1))) →
        y.mem a = w1.mem a) ∧
      y.regs (rScrBase r_p) = scrBase ∧ y.regs (rAddr r_p) = 0 ∧ y.regs (rIdx r_p) = idx + 1 ∧
      ∀ j : Fin 16, j ∈ ({5, 6, 7, 8, 13, 15} : Finset (Fin 16)) →
        y.regs (Fin.natAdd r_p j) = w1.regs (Fin.natAdd r_p j) := by
  have hinj_add := Fin.natAdd_injective 16 r_p
  have hs1 : ExecBounded w L (writeAt (rAddr r_p) (rTabBase r_p) (rIdx r_p) (rOut r_p)) w1
      ((w1.set (rAddr r_p) (tabBase + idx)).write (tabBase + idx) val) 2 :=
    writeAt_step (hinj_add.ne (by decide)) (by rw [hw_tab, hw_idx]) hw_out
      (by omega) ((Nat.add_lt_add_left hidx_lt tabBase).trans_le htop_tab)
  let s3 := w1.write (tabBase + idx) val
  have hs2_eq : ((w1.set (rAddr r_p) (tabBase + idx)).write (tabBase + idx) val).set
      (rAddr r_p) 0 = s3 :=
    Data.ext (funext fun reg => by grind) rfl
  have hs2 : ExecBounded (B := .standard) w L (.op (.const (rAddr r_p) 0))
      ((w1.set (rAddr r_p) (tabBase + idx)).write (tabBase + idx) val) s3 1 :=
    hs2_eq ▸ .const (fits_zero w)
  have hs3_scr : s3.regs (rScrBase r_p) = scrBase := hw_scr
  have hs3_len : s3.regs (rScrLen r_p) = 2 ^ (cMax * (kMax + 1)) := hw_scrLen
  have hdb : [rScrBase r_p, rPow r_p, rNext r_p, rOne r_p].Nodup :=
    (by decide : ([3, 11, 12, 13] : List (Fin 16)).Nodup).map hinj_add
  have hdl : [rScrLen r_p, rPow r_p, rNext r_p, rOne r_p].Nodup :=
    (by decide : ([8, 11, 12, 13] : List (Fin 16)).Nodup).map hinj_add
  obtain ⟨y0, hy0, hy0_out, hy0_zero, hy0_scr, hy0_len, hy0_one, hy0_pres⟩ :=
    zeroFillSliceCode_execBounded (L := L) (rScrBase r_p) (rScrLen r_p) (rPow r_p) (rNext r_p)
      (rOne r_p) hw1 hdb hdl (x := s3) (hs3_len ▸ Nat.pow_lt_pow_right one_lt_two hw0_le)
      (hs3_scr ▸ hs3_len ▸ htop_scr) (hs3_scr ▸ hs3_len ▸ hle_scr)
  have hy0_keep : ∀ k : Fin 16, k ∉ ({3, 8, 11, 12, 13} : Finset (Fin 16)) →
      y0.regs (Fin.natAdd r_p k) = w1.regs (Fin.natAdd r_p k) := fun k hk =>
    let hne (m : Fin 16) (hm : m ∈ ({3, 8, 11, 12, 13} : Finset (Fin 16)) := by decide) :
        Fin.natAdd r_p k ≠ Fin.natAdd r_p m := hinj_add.ne fun h => hk (h ▸ hm)
    (hy0_pres _ (hne 3) (hne 8) (hne 11) (hne 12) (hne 13)).trans
      (congrFun (Data.write_regs _ _ _) _)
  have hy0_idx : y0.regs (rIdx r_p) = idx := (hy0_keep 9 (by decide)).trans hw_idx
  have hfit_idx1 : Fits w (idx + 1) := (Nat.succ_le_of_lt hidx_lt).trans_lt hfit_num
  have hs4 : ExecWithin w (.op (.bin .add (rIdx r_p) (rIdx r_p) (rOne r_p))) y0
      (y0.set (rIdx r_p) (idx + 1)) 1 := by
    wram_exec [hy0_idx, hy0_one]
  refine ⟨y0.set (rIdx r_p) (idx + 1),
    (hs1.seq (hs2.seq (hy0.seq (ExecBounded.of_execWithin_regOnly (L := L)
      (by simp [IsRegOnlyCode, IsRegOnlyOp, Op.bin]) hs4)))).mono (hs3_len ▸ by omega),
    (hy0_out _ (hs3_scr ▸ hs3_len ▸ by omega)).trans (by simp [s3]),
    fun a ha1 ha2 => hy0_zero a (hs3_scr ▸ ha1) (hs3_scr ▸ hs3_len ▸ ha2),
    fun a hne' _ => (hy0_out a (hs3_scr ▸ hs3_len ▸ by omega)).trans
      (Function.update_of_ne hne' _ _),
    by wram_simp [hy0_scr, hs3_scr],
    by wram_simp [(hy0_keep 4 (by decide)).trans hw_addr],
    by wram_simp, fun j hj => ?_⟩
  rw [Data.set_regs, Function.update_of_ne (hinj_add.ne (fun h => by simp [h] at hj))]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hy0_keep 5 (by decide)
  · exact hy0_keep 6 (by decide)
  · exact hy0_keep 7 (by decide)
  · exact hy0_len.trans (hs3_len.trans hw_scrLen.symm)
  · exact hy0_one.trans hw_one.symm
  · exact hy0_keep 15 (by decide)

private theorem log_prefixIndex {k x : ℕ} (hx : x < 2 ^ k) :
    Nat.log 2 (prefixIndex k x) = k :=
  le_antisymm
    (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by grind) (by grind)))
    (Nat.le_log_of_pow_le one_lt_two (by grind))

private theorem buildPrefixEntry_pos {r_p w L tabBase scrBase kMax cMax idx : ℕ}
    {p : Program .standard r_p} {f : BitOp} {initMem : ℕ → ℕ}
    (hp : ¬p.ReadsWidth) (hc2 : 2 ≤ cMax) (hw0_le : cMax * (kMax + 1) < w)
    (hlen : p.length ≤ 2 ^ w) (htop_tab : tabBase + 2 ^ (kMax + 1) ≤ 2 ^ w)
    (hle_tab : tabBase + 2 ^ (kMax + 1) ≤ L)
    (htop_scr : scrBase + 2 ^ (cMax * (kMax + 1)) ≤ 2 ^ w)
    (hle_scr : scrBase + 2 ^ (cMax * (kMax + 1)) ≤ L)
    (hdis : tabBase + 2 ^ (kMax + 1) ≤ scrBase ∨ scrBase + 2 ^ (cMax * (kMax + 1)) ≤ tabBase)
    (heval : ∀ k (x : Fin (2 ^ k)), k ≤ kMax →
      ∃ t ≤ 2 ^ (cMax * (k + 1)), Executes (cMax * (k + 1)) p (.init [k, x.val]) (f k x) t)
    (hidx1 : 1 ≤ idx) (hidx_lt : idx < 2 ^ (kMax + 1))
    {x : Data (r_p + 16)} (hx : PrefixEntryInv tabBase scrBase kMax cMax f initMem idx x) :
    ∃ y, ExecBounded w L (buildPrefixEntryBody p) x y
        ((6 * p.length + r_p + 54) * 2 ^ (cMax * (kMax + 1))) ∧
      PrefixEntryInv tabBase scrBase kMax cMax f initMem (idx + 1) y := by
  have hw1 : 1 ≤ w := by nlinarith
  have hfit_num : Fits w (2 ^ (kMax + 1)) :=
    Nat.pow_lt_pow_right one_lt_two (by nlinarith : kMax + 1 < w)
  obtain ⟨w1, hw1_ex, hw1_out, hw1_scr, hw1_addr, hw1_mem, hw1_high⟩ :=
    buildPrefixEntry_eval (s1 := x) hp hc2 hlen hfit_num htop_scr hle_scr heval hidx1
      hidx_lt hx.scrBaseEq hx.addrZero hx.idxEq hx.oneEq hx.twoEq hx.scrZero
  obtain ⟨y, hy, hy_tab, hy_zero, hy_mem, hy_scr, hy_addr, hy_idx, hy_high⟩ :=
    storeZeroIncCode_execBounded hw1 hw0_le hfit_num htop_tab hle_tab htop_scr hle_scr hdis hidx_lt
      hw1_out hw1_scr hw1_addr
      ((hw1_high 5 (by decide)).trans hx.tabBaseEq)
      ((hw1_high 8 (by decide)).trans hx.scrLenEq)
      ((hw1_high 9 (by decide)).trans hx.idxEq)
      ((hw1_high 13 (by decide)).trans hx.oneEq)
  have hkeep : ∀ j : Fin 16, j ∈ ({5, 6, 7, 8, 13, 15} : Finset (Fin 16)) →
      y.regs (Fin.natAdd r_p j) = x.regs (Fin.natAdd r_p j) := fun j hj =>
    (hy_high j hj).trans (hw1_high j (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
  have h1k : kMax + 1 ≤ 2 ^ (cMax * (kMax + 1)) :=
    (Nat.lt_two_pow_self : _ < 2 ^ _).le.trans (Nat.pow_le_pow_right two_pos (by nlinarith))
  have h1s : 1 ≤ 2 ^ (cMax * (kMax + 1)) := Nat.one_le_two_pow
  have h_r : r_p + 25 ≤ (r_p + 25) * 2 ^ (cMax * (kMax + 1)) := Nat.le_mul_of_pos_right _ h1s
  refine ⟨y, (hw1_ex.seq hy).mono (by nlinarith), hy_scr, hy_addr,
    (hkeep 5 (by decide)).trans hx.tabBaseEq, (hkeep 6 (by decide)).trans hx.kMaxEq,
    (hkeep 7 (by decide)).trans hx.numEq, (hkeep 8 (by decide)).trans hx.scrLenEq, hy_idx,
    (hkeep 13 (by decide)).trans hx.oneEq, (hkeep 15 (by decide)).trans hx.twoEq,
    by rw [hy_mem _ (by omega) (by omega), hw1_mem _ (by omega), hx.memZero0],
    fun k₀ x₀ hk₀ hlt => ?_, hy_zero, fun a ha1 ha2 => ?_⟩
  · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with h_eq | h_lt
    · have hlog : Nat.log 2 idx = k₀ := h_eq ▸ log_prefixIndex x₀.isLt
      have hx_sub : idx - 2 ^ k₀ = x₀.val := by grind
      rw [h_eq, hy_tab]
      have hcongr : ∀ {k₁ k₂ : ℕ} {a : Fin (2 ^ k₁)} {b : Fin (2 ^ k₂)},
          k₁ = k₂ → a.val = b.val → f k₁ a = f k₂ b := by
        rintro k₁ _ a b rfl h
        exact congrArg (f k₁) (Fin.ext h)
      exact hcongr hlog (hlog ▸ hx_sub)
    · have hlt_n := prefixIndex_lt hk₀ x₀.isLt
      rw [hy_mem _ (by omega) (by omega), hw1_mem _ (by omega)]
      exact hx.pref k₀ x₀ hk₀ h_lt
  · rw [hy_mem a (fun h => ha1 ⟨h ▸ Nat.le_add_right _ _, by omega⟩) ha2, hw1_mem a (by omega)]
    exact hx.outsideMem a ha1 ha2

private theorem buildPrefixTable_setup {r_p w L tabBase scrBase kMax cMax : ℕ}
    {f : BitOp} (hc2 : 2 ≤ cMax) (hw0_le : cMax * (kMax + 1) < w)
    (hle_tab : tabBase + 2 ^ (kMax + 1) ≤ L)
    {x : Data (r_p + 16)} (hx3 : x.regs (rScrBase r_p) = scrBase)
    (hx5 : x.regs (rTabBase r_p) = tabBase) (hx6 : x.regs (rKMax r_p) = kMax)
    (hzero : ∀ a, scrBase ≤ a → a < scrBase + 2 ^ (cMax * (kMax + 1)) → x.mem a = 0) :
    ∃ y, ExecBounded w L (buildPrefixSetupCode r_p cMax) x y 10 ∧
      PrefixEntryInv (r_p := r_p) tabBase scrBase kMax cMax f x.mem 1 y := by
  have hw3 : 3 ≤ w := by
    have := Nat.mul_pos (by omega : 0 < cMax) (by omega : 0 < kMax + 1)
    nlinarith
  have hf1 : Fits w (1 : ℕ) := fits_one (by omega)
  have hf2 : Fits w (2 : ℕ) :=
    (by decide : 2 < 2 ^ 3).trans_le (Nat.pow_le_pow_right two_pos hw3)
  have hfk1 : Fits w (kMax + 1) :=
    (Nat.lt_two_pow_self : _ < 2 ^ _).trans_le (Nat.pow_le_pow_right two_pos (by nlinarith))
  have hfnum : Fits w (2 ^ (kMax + 1)) :=
    Nat.pow_lt_pow_right one_lt_two (by nlinarith : kMax + 1 < w)
  have hfc : Fits w cMax :=
    (Nat.lt_two_pow_self : _ < 2 ^ _).trans_le (Nat.pow_le_pow_right two_pos (by nlinarith))
  have hfw0 : Fits w (cMax * (kMax + 1)) := hw0_le.trans (Nat.lt_two_pow_self : _ < 2 ^ _)
  have hfscr : Fits w (2 ^ (cMax * (kMax + 1))) := Nat.pow_lt_pow_right one_lt_two hw0_le
  have hpre : ∃ s0, ExecWithin w (setupRegsCode r_p cMax) x s0 8 ∧
      s0.regs (rScrBase r_p) = scrBase ∧ s0.regs (rAddr r_p) = 0 ∧
      s0.regs (rTabBase r_p) = tabBase ∧ s0.regs (rKMax r_p) = kMax ∧
      s0.regs (rNum r_p) = 2 ^ (kMax + 1) ∧ s0.regs (rScrLen r_p) = 2 ^ (cMax * (kMax + 1)) ∧
      s0.regs (rOne r_p) = 1 ∧ s0.regs (rTwo r_p) = 2 ∧ s0.mem = x.mem := by
    dsimp only [setupRegsCode]
    wram_exec [Nat.shiftLeft_eq, one_mul]
    wram_simp [hx3, hx5, hx6]
  obtain ⟨s0, hs0, h3, h4, h5, h6, h7, h8, h13, h15, hm⟩ := hpre
  have h2n_pos : 0 < 2 ^ (kMax + 1) := Nat.two_pow_pos _
  have hs_store : ExecBounded (B := .standard) w L
      (.op (.store (rTabBase r_p) (rAddr r_p))) s0 (s0.write tabBase 0) 1 :=
    h5 ▸ h4 ▸ .store (by omega)
  have hs_idx : ExecBounded (B := .standard) w L
      (.op (.const (rIdx r_p) 1)) (s0.write tabBase 0) ((s0.write tabBase 0).set (rIdx r_p) 1) 1 :=
    .const hf1
  refine ⟨(s0.write tabBase 0).set (rIdx r_p) 1,
    ((ExecBounded.of_execWithin_regOnly (L := L)
      (by simp [setupRegsCode, IsRegOnlyCode, IsRegOnlyOp, Op.bin]) hs0).seq
      (hs_store.seq hs_idx)).mono (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by simp, fun _ _ _ hlt => by grind, fun a ha1 ha2 => by grind, fun a ha1 _ => by grind⟩
  all_goals wram_simp [h3, h4, h5, h6, h7, h8, h13, h15]

/-- Run the entry-construction loop for indices `[idx, 2 ^ (kMax + 1))` starting at `idx ≥ 1`. -/
private theorem buildPrefixTable_loop_execBounded {r_p w L tabBase scrBase kMax cMax : ℕ}
    {p : Program .standard r_p} {f : BitOp} {initMem : ℕ → ℕ} (hp : ¬p.ReadsWidth)
    (hc2 : 2 ≤ cMax) (hw0_le : cMax * (kMax + 1) < w) (hlen : p.length ≤ 2 ^ w)
    (htop_tab : tabBase + 2 ^ (kMax + 1) ≤ 2 ^ w) (hle_tab : tabBase + 2 ^ (kMax + 1) ≤ L)
    (htop_scr : scrBase + 2 ^ (cMax * (kMax + 1)) ≤ 2 ^ w)
    (hle_scr : scrBase + 2 ^ (cMax * (kMax + 1)) ≤ L)
    (hdis : tabBase + 2 ^ (kMax + 1) ≤ scrBase ∨ scrBase + 2 ^ (cMax * (kMax + 1)) ≤ tabBase)
    (heval : ∀ k (x : Fin (2 ^ k)), k ≤ kMax →
      ∃ t ≤ 2 ^ (cMax * (k + 1)), Executes (cMax * (k + 1)) p (.init [k, x.val]) (f k x) t) :
    let n := 2 ^ (kMax + 1)
    ∀ m, m < n → ∀ {s},
      PrefixEntryInv (r_p := r_p) tabBase scrBase kMax cMax f initMem (n - m) s →
      ∃ y, ExecBounded w L (.loop (.lt (rIdx r_p) (rNum r_p)) (buildPrefixEntryBody p)) s y
          (m * ((6 * p.length + r_p + 54) * 2 ^ (cMax * (kMax + 1)) + 2) + 2) ∧
        PrefixEntryInv (r_p := r_p) tabBase scrBase kMax cMax f initMem n y := by
  intro n m
  induction m with
  | zero =>
    intro _ s hs
    rw [Nat.sub_zero] at hs
    have hnot : ¬(Cond.lt (rIdx r_p) (rNum r_p)).Holds s := by
      simp only [Cond.holds_lt, hs.idxEq, hs.numEq, not_lt]
      exact le_rfl
    exact ⟨s, (ExecBounded.loop_exit hnot).mono (by omega), hs⟩
  | succ m ih =>
    intro hm s hs
    have hcond : (Cond.lt (rIdx r_p) (rNum r_p)).Holds s := by
      have hlt_n : n - (m + 1) < 2 ^ (kMax + 1) := by omega
      simp [Cond.Holds, hs.idxEq, hs.numEq, hlt_n]
    obtain ⟨s', hs', hI'⟩ := buildPrefixEntry_pos hp hc2 hw0_le hlen htop_tab hle_tab
      htop_scr hle_scr hdis heval (by omega) (by omega) hs
    obtain ⟨y, hy, hIy⟩ := ih (by omega) (by rwa [show n - m = n - (m + 1) + 1 by omega])
    exact ⟨y, (ExecBounded.loop_iter hcond hs' hy).mono (by nlinarith), hIy⟩

/-- `buildPrefixTableCode p cMax` fills `[tabBase, tabBase + 2 ^ (kMax + 1))` with `0` at
offset `0` and `f k x = Eval(p, [k, x])` at offsets `prefixIndex k x ≥ 1` within
`(6 * p.length + r_p + 56) * ((2 ^ (kMax + 1) - 1) * 2 ^ (cMax * (kMax + 1))) + 12`
instructions using scratch `[scrBase, scrBase + 2 ^ (cMax * (kMax + 1)))` and preserving
disjoint memory and base registers. Admits `p.length ≤ 2 ^ w` and regions reaching `2 ^ w`. -/
theorem buildPrefixTableCode_execBounded {r_p w L tabBase scrBase kMax cMax : ℕ}
    {p : Program .standard r_p} {f : BitOp}
    (hp : ¬p.ReadsWidth) (hc2 : 2 ≤ cMax) (hlen : p.length ≤ 2 ^ w)
    (htop_tab : tabBase + 2 ^ (kMax + 1) ≤ 2 ^ w) (hle_tab : tabBase + 2 ^ (kMax + 1) ≤ L)
    (htop_scr : scrBase + 2 ^ (cMax * (kMax + 1)) ≤ 2 ^ w)
    (hle_scr : scrBase + 2 ^ (cMax * (kMax + 1)) ≤ L)
    (hdis : tabBase + 2 ^ (kMax + 1) ≤ scrBase ∨ scrBase + 2 ^ (cMax * (kMax + 1)) ≤ tabBase)
    (heval : ∀ k (x : Fin (2 ^ k)), k ≤ kMax →
      ∃ t ≤ 2 ^ (cMax * (k + 1)), Executes (cMax * (k + 1)) p (.init [k, x.val]) (f k x) t)
    {x : Data (r_p + 16)} (hx3 : x.regs (Fin.natAdd r_p 3) = scrBase)
    (hx5 : x.regs (Fin.natAdd r_p 5) = tabBase) (hx6 : x.regs (Fin.natAdd r_p 6) = kMax)
    (hzero : ∀ a, scrBase ≤ a → a < scrBase + 2 ^ (cMax * (kMax + 1)) → x.mem a = 0) :
    ∃ y, ExecBounded w L (buildPrefixTableCode p cMax) x y
        ((6 * p.length + r_p + 56) * ((2 ^ (kMax + 1) - 1) * 2 ^ (cMax * (kMax + 1))) + 12) ∧
      (∀ k (x₀ : Fin (2 ^ k)), k ≤ kMax → y.mem (tabBase + prefixIndex k x₀.val) = f k x₀) ∧
      y.mem tabBase = 0 ∧
      (∀ a, scrBase ≤ a → a < scrBase + 2 ^ (cMax * (kMax + 1)) → y.mem a = 0) ∧
      (∀ a, ¬(tabBase ≤ a ∧ a < tabBase + 2 ^ (kMax + 1)) →
        ¬(scrBase ≤ a ∧ a < scrBase + 2 ^ (cMax * (kMax + 1))) → y.mem a = x.mem a) ∧
      y.regs (Fin.natAdd r_p 3) = scrBase ∧ y.regs (Fin.natAdd r_p 4) = 0 ∧
      y.regs (Fin.natAdd r_p 5) = tabBase ∧ y.regs (Fin.natAdd r_p 6) = kMax := by
  have hw0_le : cMax * (kMax + 1) < w := by
    have h2n_pos : 0 < 2 ^ (kMax + 1) := Nat.two_pow_pos _
    have h2w0_lt : 2 ^ (cMax * (kMax + 1)) < 2 ^ w := by
      rcases hdis with h | h <;> omega
    exact (Nat.pow_lt_pow_iff_right one_lt_two).mp h2w0_lt
  obtain ⟨s0, hs0, hI0⟩ := buildPrefixTable_setup (L := L) (f := f) hc2 hw0_le hle_tab
    hx3 hx5 hx6 hzero
  let n := 2 ^ (kMax + 1)
  have h1n : 1 ≤ n := Nat.one_le_two_pow
  obtain ⟨y, hy, hIy⟩ := buildPrefixTable_loop_execBounded hp hc2 hw0_le hlen htop_tab hle_tab
    htop_scr hle_scr hdis heval (n - 1) (Nat.sub_lt h1n Nat.one_pos)
    (by simpa [n, Nat.sub_sub_self h1n] using hI0)
  have h1 : 1 ≤ 2 ^ (cMax * (kMax + 1)) := Nat.one_le_two_pow
  have htime : 10 + ((n - 1) * ((6 * p.length + r_p + 54) * 2 ^ (cMax * (kMax + 1)) + 2) + 2) ≤
      (6 * p.length + r_p + 56) * ((n - 1) * 2 ^ (cMax * (kMax + 1))) + 12 := by
    have : (n - 1) * 2 ≤ 2 * ((n - 1) * 2 ^ (cMax * (kMax + 1))) := by nlinarith
    nlinarith
  exact ⟨y, (hs0.seq hy).mono htime, fun k x₀ hk => hIy.pref k x₀ hk (prefixIndex_lt hk x₀.isLt),
    hIy.memZero0, hIy.scrZero, hIy.outsideMem, hIy.scrBaseEq, hIy.addrZero, hIy.tabBaseEq,
    hIy.kMaxEq⟩

end Cslib.WordRAM.FourRussians
