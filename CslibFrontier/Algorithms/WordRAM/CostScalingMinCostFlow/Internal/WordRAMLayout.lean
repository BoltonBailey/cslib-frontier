/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Optimality
public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.WordRAMCode
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Tactic.WramOmega.Init
import CslibFrontier.Computability.GenericRAM.Signed.Fits
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.List.RowMajorFinRange
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Word-RAM memory layout, context invariants, and loop/frame combinators

Defines the flat workspace address map (`inCostAddr` .. `outAddr`), word-width fit lemmas, the
persistent context invariant `CtxInv` and `ctxPreserve` macro, register-frame helper `RegFrame` and
`regFrame` macro, the matrix representation `WorkRep`, loop combinators (`exec_loop_count_zero`,
`exec_loop_2d`), and the specs for `setupCode`, `zeroNOutCode`, and `infeasOutCode`.

## Implementation notes

* `WorkRep` asserts that the workspace `cap`, `scCost`, and `flow` arrays faithfully store an
  `N × N` network `M` (for either Phase I with `N = n + 1` or Phase II with `N = n`) and a
  pseudoflow `f`.
* `zeroNOutCode_spec` proves `outputList y.mem (y.regs outBase) = [1]`, keeping this internal
  module decoupled from `CostFlowInstance.answerWords`.
-/

public section

namespace Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal

open Cslib.WordRAM
open Cslib.WordRAM.Signed
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.CostNetwork
open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow

/-! ### Workspace address layout and disjointness -/

/-- Base address of the encoded input cost matrix. -/
@[expose] def inCostAddr (n : ℕ) : ℕ := 2 + n * n
/-- Base address of the encoded input balance vector. -/
@[expose] def inBalAddr (n : ℕ) : ℕ := 2 + 2 * n * n
/-- Base address of the workspace capacity array. -/
@[expose] def capAddr (n : ℕ) : ℕ := 2 + 2 * n * n + n
/-- Base address of the workspace scaled-cost array. -/
@[expose] def scCostAddr (n : ℕ) : ℕ := capAddr n + (n + 1) * (n + 1)
/-- Base address of the workspace flow array. -/
@[expose] def flowAddr (n : ℕ) : ℕ := scCostAddr n + (n + 1) * (n + 1)
/-- Base address of the workspace signed excess vector. -/
@[expose] def exAddr (n : ℕ) : ℕ := flowAddr n + (n + 1) * (n + 1)
/-- Base address of the workspace signed potential vector. -/
@[expose] def piAddr (n : ℕ) : ℕ := exAddr n + (n + 1)
/-- Base address of the workspace current-arc cursor vector. -/
@[expose] def curAddr (n : ℕ) : ℕ := piAddr n + (n + 1)
/-- Base address of the workspace topological order array. -/
@[expose] def ordAddr (n : ℕ) : ℕ := curAddr n + (n + 1)
/-- Base address of the output list buffer. -/
@[expose] def outAddr (n : ℕ) : ℕ := ordAddr n + (n + 1)

attribute [scoped wram_arith]
  inCostAddr inBalAddr capAddr scCostAddr flowAddr exAddr piAddr curAddr ordAddr outAddr

theorem cap_ne_scCost {n a b : ℕ} (ha : a < (n + 1) * (n + 1)) :
    capAddr n + a ≠ scCostAddr n + b := by wram_omega
theorem cap_ne_flow {n a b : ℕ} (ha : a < (n + 1) * (n + 1)) :
    capAddr n + a ≠ flowAddr n + b := by wram_omega
theorem scCost_ne_flow {n a b : ℕ} (ha : a < (n + 1) * (n + 1)) :
    scCostAddr n + a ≠ flowAddr n + b := by wram_omega
theorem ex_ne_cur {n a b : ℕ} (ha : a < n + 1) :
    exAddr n + a ≠ curAddr n + b := by wram_omega
theorem ex_ne_ord {n a b : ℕ} (ha : a < n + 1) :
    exAddr n + a ≠ ordAddr n + b := by wram_omega
theorem cur_ne_ord {n a b : ℕ} (ha : a < n + 1) :
    curAddr n + a ≠ ordAddr n + b := by wram_omega

/-! ### Initial memory readout and word-size fit lemmas -/

section InitMemAndFits

private theorem init_mem_n (inst : CostFlowInstance) :
    (Data.init inst.encode : Data 38).mem 1 = inst.n := rfl

private theorem init_mem_encode_tail (inst : CostFlowInstance) (k : ℕ) :
    (Data.init inst.encode : Data 38).mem (2 + k) =
      ((((List.finRange inst.n).flatMap fun a => (List.finRange inst.n).map fun b =>
          inst.cap a b) ++
        ((List.finRange inst.n).flatMap fun a => (List.finRange inst.n).map fun b =>
          Signed.encode (inst.cost a b))) ++
        ((List.finRange inst.n).map fun v => Signed.encode (inst.balance v)))[k]?.getD 0 := by
  have h2k : 2 + k = (1 + k) + 1 := by omega
  have h1k : 1 + k = k + 1 := by omega
  have h1 : (Data.init inst.encode : Data 38).mem (2 + k) = inst.encode.getD (1 + k) 0 := by
    rw [h2k]
    exact Data.init_mem_succ inst.encode _
  rw [h1, CostFlowInstance.encode, List.getD_eq_getElem?_getD, h1k, List.getElem?_cons_succ]

private theorem init_mem_cap (inst : CostFlowInstance) (u v : Fin inst.n) :
    (Data.init inst.encode : Data 38).mem (2 + (u.val * inst.n + v.val)) = inst.cap u v := by
  rw [init_mem_encode_tail]
  set capL := (List.finRange inst.n).flatMap fun a => (List.finRange inst.n).map fun b =>
    inst.cap a b
  have hcapLen : capL.length = inst.n * inst.n := List.length_flatMap_finRange _
  have hlt1 : u.val * inst.n + v.val < capL.length :=
    hcapLen.symm ▸ List.mul_add_lt_sq u.isLt v.isLt
  have hlt12 : u.val * inst.n + v.val < (capL ++
      ((List.finRange inst.n).flatMap fun a => (List.finRange inst.n).map fun b =>
        Signed.encode (inst.cost a b))).length := by
    simp only [List.length_append]
    omega
  rw [List.getElem?_append_left hlt12,
    List.getElem?_append_left hlt1, List.getElem?_eq_getElem hlt1, Option.getD_some]
  exact List.getElem_flatMap_finRange inst.cap u v hlt1

private theorem init_mem_cost (inst : CostFlowInstance) (u v : Fin inst.n) :
    (Data.init inst.encode : Data 38).mem (inCostAddr inst.n + (u.val * inst.n + v.val)) =
      Signed.encode (inst.cost u v) := by
  have haddr : inCostAddr inst.n + (u.val * inst.n + v.val) =
      2 + (inst.n * inst.n + (u.val * inst.n + v.val)) := by wram_omega
  rw [haddr, init_mem_encode_tail]
  set capL := (List.finRange inst.n).flatMap fun a => (List.finRange inst.n).map fun b =>
    inst.cap a b
  set costL := (List.finRange inst.n).flatMap fun a => (List.finRange inst.n).map fun b =>
    Signed.encode (inst.cost a b)
  have hcapLen : capL.length = inst.n * inst.n := List.length_flatMap_finRange _
  have hcostLen : costL.length = inst.n * inst.n := List.length_flatMap_finRange _
  have hlt2 : u.val * inst.n + v.val < costL.length :=
    hcostLen.symm ▸ List.mul_add_lt_sq u.isLt v.isLt
  have hlt12 : inst.n * inst.n + (u.val * inst.n + v.val) < (capL ++ costL).length := by
    simp only [List.length_append, hcapLen, hcostLen]
    omega
  rw [List.getElem?_append_left hlt12,
    List.getElem?_append_right (by omega), hcapLen, Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hlt2, Option.getD_some]
  exact List.getElem_flatMap_finRange (fun a b => Signed.encode (inst.cost a b)) u v hlt2

private theorem init_mem_bal (inst : CostFlowInstance) (v : Fin inst.n) :
    (Data.init inst.encode : Data 38).mem (inBalAddr inst.n + v.val) =
      Signed.encode (inst.balance v) := by
  have haddr : inBalAddr inst.n + v.val = 2 + (2 * inst.n * inst.n + v.val) := by wram_omega
  rw [haddr, init_mem_encode_tail]
  have h12Len : (((List.finRange inst.n).flatMap fun a => (List.finRange inst.n).map fun b =>
      inst.cap a b) ++ ((List.finRange inst.n).flatMap fun a => (List.finRange inst.n).map fun b =>
      Signed.encode (inst.cost a b))).length = 2 * inst.n * inst.n := by
    rw [List.length_append, List.length_flatMap_finRange, List.length_flatMap_finRange]
    ring
  rw [List.getElem?_append_right (by omega), h12Len, Nat.add_sub_cancel_left,
    List.getElem?_map, List.getElem?_eq_getElem (by simp [v.isLt]), List.getElem_finRange]
  rfl

private theorem wordBound_ge_addr (inst : CostFlowInstance) :
    16 * (inst.n + 1) ^ 2 + 32 ≤ inst.wordBound := by
  unfold CostFlowInstance.wordBound
  have h1 : 16 * (inst.n + 1) ^ 2 * 1 ≤ 16 * (inst.n + 1) ^ 2 * (inst.maxCap + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

end InitMemAndFits

section FitsLemmas

variable {inst : CostFlowInstance} {w : ℕ}

theorem fits_addr (hw : Fits w inst.wordBound) {a : ℕ} (ha : a ≤ 16 * (inst.n + 1) ^ 2 + 32) :
    Fits w a :=
  hw.of_le (ha.trans (wordBound_ge_addr inst))

private theorem width_ge_six (hw : Fits w inst.wordBound) : 6 ≤ w := by
  have h32 : 32 < 2 ^ w := hw.of_le (by
    unfold CostFlowInstance.wordBound
    omega)
  by_contra hlt
  have hpow : 2 ^ w ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem signed_fits_of_eight_mul (hw : Fits w inst.wordBound) {z : ℤ}
    (hz : 8 * (z.natAbs + 1) ≤ inst.wordBound) : GenericRAM.Signed.Fits (w - 2) z := by
  have hw6 := width_ge_six hw
  have hpow : 2 ^ w = 8 * 2 ^ (w - 2 - 1) := by
    have heq : w = (w - 2 - 1) + 3 := by omega
    conv_lhs => rw [heq, pow_add]
    ring
  have hlt8 : 8 * (z.natAbs + 1) < 2 ^ w := hw.of_le hz
  have habs_lt : z.natAbs < 2 ^ (w - 2 - 1) := by omega
  have h2p : (0 : ℤ) ≤ (2 : ℤ) ^ (w - 2 - 1) := by positivity
  have hnat : GenericRAM.Signed.Fits (w - 2) ((z.natAbs : ℕ) : ℤ) :=
    ⟨by omega, by omega, by exact_mod_cast habs_lt⟩
  exact hnat.of_natAbs_le (by simp)

theorem signed_fits_cost_bound (hw : Fits w inst.wordBound) (hn : 0 < inst.n) {z : ℤ}
    (hz : z.natAbs ≤ (12 * inst.n + 14) * (inst.n + 2) * (inst.maxAbsCost + 1)) :
    GenericRAM.Signed.Fits (w - 2) z := by
  refine signed_fits_of_eight_mul hw ?_
  unfold CostFlowInstance.wordBound
  have hA : 12 * inst.n + 14 ≤ 24 * inst.n + 2 := by omega
  have hB : (12 * inst.n + 14) * (inst.n + 2) * (inst.maxAbsCost + 1) ≤
      (24 * inst.n + 2) * (inst.n + 2) * (inst.maxAbsCost + 1) := by gcongr
  have hC : (24 * inst.n + 2) * (inst.n + 2) * (inst.maxAbsCost + 1) + 1 ≤
      (24 * inst.n + 2) * (inst.n + 2) * (inst.maxAbsCost + 2) := by nlinarith only []
  have hD : 8 * (z.natAbs + 1) ≤
      8 * ((24 * inst.n + 2) * (inst.n + 2) * (inst.maxAbsCost + 2)) :=
    Nat.mul_le_mul_left 8 (by omega)
  have hE : 8 * ((24 * inst.n + 2) * (inst.n + 2) * (inst.maxAbsCost + 2)) =
      8 * (24 * inst.n + 2) * (inst.n + 2) * (inst.maxAbsCost + 2) := by ring
  omega

theorem signed_fits_ex_bound (hw : Fits w inst.wordBound) {z : ℤ}
    (hz : z.natAbs ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap) :
    GenericRAM.Signed.Fits (w - 2) z := by
  refine signed_fits_of_eight_mul hw ?_
  unfold CostFlowInstance.wordBound
  have h1 : 1 ≤ (inst.n + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
  have h2 : 8 * (2 * (inst.n + 1) ^ 2 * inst.maxCap + 1) ≤
      16 * (inst.n + 1) ^ 2 * (inst.maxCap + 2) := by nlinarith only [h1]
  omega

theorem fits_val_of_ex_bound (hw : Fits w inst.wordBound) {k : ℕ}
    (hk : k ≤ 4 * (inst.n + 1) ^ 2 * inst.maxCap + 2) : Fits w k := by
  refine hw.of_le ?_
  unfold CostFlowInstance.wordBound
  have h1 : 1 ≤ (inst.n + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
  nlinarith only [hk, h1]

theorem fits_val_of_cost_bound (hw : Fits w inst.wordBound) (hn : 0 < inst.n) {k : ℕ}
    (hk : k ≤ 2 * (12 * inst.n + 14) * (inst.n + 2) * (inst.maxAbsCost + 1) + 2) :
    Fits w k := by
  refine hw.of_le ?_
  unfold CostFlowInstance.wordBound
  have hA : 2 * (12 * inst.n + 14) ≤ 8 * (24 * inst.n + 2) := by omega
  have hB : 2 * (12 * inst.n + 14) * (inst.n + 2) * (inst.maxAbsCost + 1) ≤
      8 * (24 * inst.n + 2) * (inst.n + 2) * (inst.maxAbsCost + 2) := by
    gcongr
    omega
  omega

theorem exec_signedAdd_w (hw : Fits w inst.wordBound) {a b : ℤ}
    (ha : GenericRAM.Signed.Fits (w - 2) a) (hb : GenericRAM.Signed.Fits (w - 2) b)
    (x : Data 38) (hxa : x.regs Signed.left = Signed.encode a)
    (hxb : x.regs Signed.right = Signed.encode b) :
    ∃ y, ExecWithin w Signed.add x y 15 ∧
      y.regs Signed.result = Signed.encode (a + b) ∧ Signed.Frame x y := by
  have hw6 := width_ge_six hw
  have hw_eq : (w - 2) + 2 = w := by omega
  obtain ⟨y, hy_ex, hy_res, hy_fr⟩ := Signed.exec_add ha hb x hxa hxb
  rw [hw_eq] at hy_ex
  exact ⟨y, hy_ex, hy_res, hy_fr⟩

theorem exec_signedSub_w (hw : Fits w inst.wordBound) {a b : ℤ}
    (ha : GenericRAM.Signed.Fits (w - 2) a) (hb : GenericRAM.Signed.Fits (w - 2) b)
    (x : Data 38) (hxa : x.regs Signed.left = Signed.encode a)
    (hxb : x.regs Signed.right = Signed.encode b) :
    ∃ y, ExecWithin w Signed.subtract x y 17 ∧
      y.regs Signed.result = Signed.encode (a - b) ∧ Signed.Frame x y := by
  have hw6 := width_ge_six hw
  have hw_eq : (w - 2) + 2 = w := by omega
  obtain ⟨y, hy_ex, hy_res, hy_fr⟩ := Signed.exec_subtract ha hb x hxa hxb
  rw [hw_eq] at hy_ex
  exact ⟨y, hy_ex, hy_res, hy_fr⟩

private theorem outAddr_add_le (n : ℕ) :
    outAddr n + (n * n + n + 4) ≤ 16 * (n + 1) ^ 2 + 32 := by
  unfold outAddr ordAddr curAddr piAddr exAddr flowAddr scCostAddr capAddr
  nlinarith only []

theorem fits_addr_of_le_2n (hw : Fits w inst.wordBound) {k : ℕ} (hk : k ≤ 2 * inst.n + 2) :
    Fits w k :=
  fits_addr hw (by nlinarith only [hk])

theorem fits_addr_of_le_sq (hw : Fits w inst.wordBound) {k : ℕ}
    (hk : k ≤ (inst.n + 1) * (inst.n + 1)) : Fits w k :=
  fits_addr hw (by nlinarith only [hk])

private theorem fits_le_out_end (hw : Fits w inst.wordBound) {a : ℕ}
    (ha : a ≤ outAddr inst.n + (inst.n * inst.n + inst.n + 4)) : Fits w a :=
  fits_addr hw (ha.trans (outAddr_add_le inst.n))

theorem fits_capAddr_add (hw : Fits w inst.wordBound) {k : ℕ}
    (hk : k ≤ (inst.n + 1) * (inst.n + 1)) : Fits w (capAddr inst.n + k) :=
  fits_le_out_end hw (by wram_omega)

theorem fits_scCostAddr_add (hw : Fits w inst.wordBound) {k : ℕ}
    (hk : k ≤ (inst.n + 1) * (inst.n + 1)) : Fits w (scCostAddr inst.n + k) :=
  fits_le_out_end hw (by wram_omega)

theorem fits_flowAddr_add (hw : Fits w inst.wordBound) {k : ℕ}
    (hk : k ≤ (inst.n + 1) * (inst.n + 1)) : Fits w (flowAddr inst.n + k) :=
  fits_le_out_end hw (by wram_omega)

theorem fits_exAddr_add (hw : Fits w inst.wordBound) {k : ℕ} (hk : k ≤ inst.n + 1) :
    Fits w (exAddr inst.n + k) :=
  fits_le_out_end hw (by wram_omega)

theorem fits_piAddr_add (hw : Fits w inst.wordBound) {k : ℕ} (hk : k ≤ inst.n + 1) :
    Fits w (piAddr inst.n + k) :=
  fits_le_out_end hw (by wram_omega)

theorem fits_curAddr_add (hw : Fits w inst.wordBound) {k : ℕ} (hk : k ≤ inst.n + 1) :
    Fits w (curAddr inst.n + k) :=
  fits_le_out_end hw (by wram_omega)

theorem fits_ordAddr_add (hw : Fits w inst.wordBound) {k : ℕ} (hk : k ≤ inst.n + 1) :
    Fits w (ordAddr inst.n + k) :=
  fits_le_out_end hw (by wram_omega)

theorem fits_outAddr_add (hw : Fits w inst.wordBound) {k : ℕ}
    (hk : k ≤ inst.n * inst.n + inst.n + 4) : Fits w (outAddr inst.n + k) :=
  fits_le_out_end hw (by wram_omega)

end FitsLemmas

/-! ### Persistent context invariant `CtxInv`, `WorkRep`, and basic code specs -/

/-- Persistent register and read-only input-memory invariant maintained after `setupCode`. -/
structure CtxInv (inst : CostFlowInstance) (x : Data 38) : Prop where
  /-- Constant register `cZero` holds `0`. -/
  hcZero : x.regs cZero = 0
  /-- Constant register `cOne` holds `1`. -/
  hcOne : x.regs cOne = 1
  /-- Constant register `cTwo` holds `2`. -/
  hcTwo : x.regs cTwo = 2
  /-- `rNOrig` holds `inst.n`. -/
  hrNOrig : x.regs rNOrig = inst.n
  /-- `rInCost` holds `inCostAddr inst.n`. -/
  hrInCost : x.regs rInCost = inCostAddr inst.n
  /-- `rInBal` holds `inBalAddr inst.n`. -/
  hrInBal : x.regs rInBal = inBalAddr inst.n
  /-- `baseCap` holds `capAddr inst.n`. -/
  hbaseCap : x.regs baseCap = capAddr inst.n
  /-- `baseScCost` holds `scCostAddr inst.n`. -/
  hbaseScCost : x.regs baseScCost = scCostAddr inst.n
  /-- `baseFlow` holds `flowAddr inst.n`. -/
  hbaseFlow : x.regs baseFlow = flowAddr inst.n
  /-- `baseEx` holds `exAddr inst.n`. -/
  hbaseEx : x.regs baseEx = exAddr inst.n
  /-- `basePi` holds `piAddr inst.n`. -/
  hbasePi : x.regs basePi = piAddr inst.n
  /-- `baseCur` holds `curAddr inst.n`. -/
  hbaseCur : x.regs baseCur = curAddr inst.n
  /-- `baseOrd` holds `ordAddr inst.n`. -/
  hbaseOrd : x.regs baseOrd = ordAddr inst.n
  /-- `outBase` holds `outAddr inst.n`. -/
  houtBase : x.regs outBase = outAddr inst.n
  /-- Read-only input memory below `capAddr inst.n` agrees with `Data.init inst.encode`. -/
  mem_input : ∀ a < capAddr inst.n, x.mem a = (Data.init inst.encode : Data 38).mem a

private theorem CtxInv.of_regs_mem {inst : CostFlowInstance} {x y : Data 38} (hx : CtxInv inst x)
    (hr : ∀ i : Fin 38, 9 ≤ i.val → i.val ≤ 22 → y.regs i = x.regs i)
    (hm : ∀ a < capAddr inst.n, y.mem a = x.mem a) : CtxInv inst y where
  hcZero := (hr cZero (by decide) (by decide)).trans hx.hcZero
  hcOne := (hr cOne (by decide) (by decide)).trans hx.hcOne
  hcTwo := (hr cTwo (by decide) (by decide)).trans hx.hcTwo
  hrNOrig := (hr rNOrig (by decide) (by decide)).trans hx.hrNOrig
  hrInCost := (hr rInCost (by decide) (by decide)).trans hx.hrInCost
  hrInBal := (hr rInBal (by decide) (by decide)).trans hx.hrInBal
  hbaseCap := (hr baseCap (by decide) (by decide)).trans hx.hbaseCap
  hbaseScCost := (hr baseScCost (by decide) (by decide)).trans hx.hbaseScCost
  hbaseFlow := (hr baseFlow (by decide) (by decide)).trans hx.hbaseFlow
  hbaseEx := (hr baseEx (by decide) (by decide)).trans hx.hbaseEx
  hbasePi := (hr basePi (by decide) (by decide)).trans hx.hbasePi
  hbaseCur := (hr baseCur (by decide) (by decide)).trans hx.hbaseCur
  hbaseOrd := (hr baseOrd (by decide) (by decide)).trans hx.hbaseOrd
  houtBase := (hr outBase (by decide) (by decide)).trans hx.houtBase
  mem_input a ha := (hm a ha).trans (hx.mem_input a ha)

theorem CtxInv.set {inst : CostFlowInstance} {x : Data 38} (hx : CtxInv inst x)
    {r : Fin 38} (hr : r.val < 9 ∨ 23 ≤ r.val) (v : ℕ) : CtxInv inst (x.set r v) :=
  hx.of_regs_mem (fun i hi1 hi2 => by
    have hne : i ≠ r := fun heq => by
      rw [heq] at hi1 hi2
      omega
    simp [Data.set, Function.update_of_ne hne]) (fun _ _ => rfl)

theorem CtxInv.write_ge {inst : CostFlowInstance} {x : Data 38} (hx : CtxInv inst x)
    {a : ℕ} (ha : capAddr inst.n ≤ a) (v : ℕ) : CtxInv inst (x.write a v) :=
  hx.of_regs_mem (fun _ _ _ => rfl) fun b hb => Data.write_mem_of_ne (by omega) _

theorem CtxInv.of_delimit {inst : CostFlowInstance} {x y : Data 38} (hx : CtxInv inst x)
    (hfr : Signed.Frame x y) : CtxInv inst y :=
  hx.of_regs_mem (fun i hi1 _ => hfr.2 i (Or.inr hi1)) fun a _ => congrFun hfr.1 a

/-- Discharge `CtxInv inst _` across chains of scratch/mutable `Data.set` and workspace
`Data.write` updates (`capAddr inst.n ≤ a`). -/
scoped macro "ctxPreserve" : tactic =>
  `(tactic| repeat first
    | assumption
    | (refine CtxInv.set ?_ (by decide) _)
    | (refine CtxInv.write_ge ?_ (by first | assumption | wram_omega) _))

/-- Registers outside `S` retain their values from `x` to `y`. -/
abbrev RegFrame (S : List (Fin 38)) (x y : Data 38) : Prop :=
  ∀ r : Fin 38, r ∉ S → y.regs r = x.regs r

/-- Scratch registers `0 .. 8` reserved for `Signed.add` and `Signed.subtract`. -/
@[expose] def signedScratchRegs : List (Fin 38) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
   ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩]

theorem RegFrame.refl {S : List (Fin 38)} (x : Data 38) : RegFrame S x x :=
  fun _ _ => rfl

theorem RegFrame.set {S : List (Fin 38)} {x y : Data 38} (h : RegFrame S x y)
    {r : Fin 38} (hr : r ∈ S := by decide) (v : ℕ) : RegFrame S x (y.set r v) :=
  fun r' hr' => (Data.set_regs_of_ne (fun (heq : r' = r) => hr' (heq ▸ hr)) v).trans (h r' hr')

theorem RegFrame.write {S : List (Fin 38)} {x y : Data 38} (h : RegFrame S x y)
    (a v : ℕ) : RegFrame S x (y.write a v) :=
  h

theorem RegFrame.apply {S : List (Fin 38)} {x y : Data 38} (h : RegFrame S x y)
    (r : Fin 38) (hr : r ∉ S := by decide) : y.regs r = x.regs r :=
  h r hr

theorem RegFrame.trans {S : List (Fin 38)} {x y z : Data 38}
    (h₁ : RegFrame S x y) (h₂ : RegFrame S y z) : RegFrame S x z :=
  fun r hr => (h₂ r hr).trans (h₁ r hr)

theorem RegFrame.mono {S₁ S₂ : List (Fin 38)} {x y : Data 38}
    (h : RegFrame S₁ x y) (hsub : ∀ r ∈ S₁, r ∈ S₂ := by decide) : RegFrame S₂ x y :=
  fun r hr => h r fun h1 => hr (hsub r h1)

/-- Discharge `RegFrame S x y` across chains of `Data.set` and `Data.write` updates. -/
scoped macro "regFrame" : tactic =>
  `(tactic| repeat first
    | exact RegFrame.refl _
    | assumption
    | (refine RegFrame.set ?_ (by decide) _)
    | (refine RegFrame.write ?_ _ _))

private theorem RegFrame.of_ge_9 {x y : Data 38}
    (h : ∀ r : Fin 38, 9 ≤ r.val → y.regs r = x.regs r) :
    RegFrame signedScratchRegs x y := fun r hr =>
  h r (Nat.le_of_not_lt fun hlt => hr (by
    have hall : ∀ i : Fin 38, i.val < 9 → i ∈ signedScratchRegs := by decide
    exact hall r hlt))

theorem RegFrame.of_signedFrame {x y : Data 38} (h : Signed.Frame x y) :
    RegFrame signedScratchRegs x y :=
  RegFrame.of_ge_9 fun r hr => h.2 r (Or.inr hr)

theorem RegFrame.ctxInv {inst : CostFlowInstance} {S : List (Fin 38)} {x y : Data 38}
    (hx : CtxInv inst x) (hfr : RegFrame S x y)
    (hm : ∀ a < capAddr inst.n, y.mem a = x.mem a)
    (hdisj : ∀ r ∈ S, r.val < 9 ∨ 23 ≤ r.val := by decide) : CtxInv inst y :=
  hx.of_regs_mem (fun i hi1 hi2 => hfr i fun hmem => by
    rcases hdisj i hmem with h | h <;> omega) hm

private theorem input_cell_lt_capAddr {n : ℕ} (u v : Fin n) :
    2 + (u.val * n + v.val) < capAddr n ∧ inCostAddr n + (u.val * n + v.val) < capAddr n := by
  have hlt := List.mul_add_lt_sq u.isLt v.isLt
  have h2 : 2 * n * n = n * n + n * n := by ring
  exact ⟨by wram_omega, by wram_omega⟩

theorem CtxInv.mem_cap {inst : CostFlowInstance} {x : Data 38} (hx : CtxInv inst x)
    (u v : Fin inst.n) : x.mem (2 + (u.val * inst.n + v.val)) = inst.cap u v :=
  (hx.mem_input _ (input_cell_lt_capAddr u v).1).trans (init_mem_cap inst u v)

theorem CtxInv.mem_cost {inst : CostFlowInstance} {x : Data 38} (hx : CtxInv inst x)
    (u v : Fin inst.n) :
    x.mem (inCostAddr inst.n + (u.val * inst.n + v.val)) = Signed.encode (inst.cost u v) :=
  (hx.mem_input _ (input_cell_lt_capAddr u v).2).trans (init_mem_cost inst u v)

theorem CtxInv.mem_bal {inst : CostFlowInstance} {x : Data 38} (hx : CtxInv inst x)
    (v : Fin inst.n) : x.mem (inBalAddr inst.n + v.val) = Signed.encode (inst.balance v) := by
  rw [hx.mem_input _ (by wram_omega [v.isLt])]
  exact init_mem_bal inst v

/-- Workspace arrays `baseCap`, `baseScCost`, `baseFlow` represent `M : CostNetwork (Fin N) ℤ`
(with scaled costs `scaledNetwork M`) and pseudoflow `f`. -/
structure WorkRep (n N : ℕ) (M : CostNetwork (Fin N) ℤ) (f : Pseudoflow M)
    (mem : ℕ → ℕ) : Prop where
  /-- Capacity matrix stored row-major at `capAddr n`. -/
  hcap : ∀ u v : Fin N, mem (capAddr n + (u.val * N + v.val)) = M.cap u v
  /-- Signed-encoded scaled cost matrix stored row-major at `scCostAddr n`. -/
  hcost : ∀ u v : Fin N,
    mem (scCostAddr n + (u.val * N + v.val)) = Signed.encode ((scaledNetwork M).cost u v)
  /-- Pseudoflow matrix stored row-major at `flowAddr n`. -/
  hflow : ∀ u v : Fin N, mem (flowAddr n + (u.val * N + v.val)) = f.toFun u v

theorem WorkRep.of_agree_lt_ex {n N : ℕ} {M : CostNetwork (Fin N) ℤ} {f : Pseudoflow M}
    {m m' : ℕ → ℕ} (hrep : WorkRep n N M f m) (hN : N ≤ n + 1)
    (hlt : ∀ a < exAddr n, m' a = m a) : WorkRep n N M f m' := by
  have hsq : N * N ≤ (n + 1) * (n + 1) := Nat.mul_le_mul hN hN
  refine ⟨fun u v => ?_, fun u v => ?_, fun u v => ?_⟩
  · have hlt_uv := List.mul_add_lt_sq u.isLt v.isLt
    rw [hlt _ (by wram_omega)]
    exact hrep.hcap u v
  · have hlt_uv := List.mul_add_lt_sq u.isLt v.isLt
    rw [hlt _ (by wram_omega)]
    exact hrep.hcost u v
  · have hlt_uv := List.mul_add_lt_sq u.isLt v.isLt
    rw [hlt _ (by wram_omega)]
    exact hrep.hflow u v

theorem exec_loop_count_zero (w : ℕ) {rLim : Fin 38} {bound : ℕ}
    (body : Code .standard 38) (rIdx : Fin 38) (stepB : ℕ)
    (P : ℕ → Data 38 → Prop)
    (hlim : ∀ s k, P k s → s.regs rLim = bound)
    (hstep : ∀ k (s : Data 38), k < bound → s.regs rIdx = k → P k s →
      ∃ s', ExecWithin w body s s' stepB ∧ P (k + 1) s' ∧ s'.regs rIdx = k + 1)
    {x : Data 38} (h0 : x.regs rIdx = 0) (hxP : P 0 x) :
    ∃ y, ExecWithin w (Code.loop (.lt rIdx rLim) body) x y (bound * (stepB + 2) + 2) ∧
      P bound y := by
  have hle0 : x.regs rIdx ≤ bound := h0 ▸ Nat.zero_le _
  obtain ⟨y, hy_ex, hy_P, _⟩ := ExecWithin.loop_count P (fun s hs => hlim s _ hs)
    (fun s hs hlt => hstep (s.regs rIdx) s hlt rfl hs) hle0 (h0 ▸ hxP)
  rw [h0, Nat.sub_zero] at hy_ex
  exact ⟨y, hy_ex, hy_P⟩

theorem exec_inc_reg {inst : CostFlowInstance} {w : ℕ} {x : Data 38}
    (hx : CtxInv inst x) (r : Fin 38) {k : ℕ} (hr : x.regs r = k) (hf : Fits w (k + 1)) :
    ExecWithin (B := .standard) w (ram[ r ← r + cOne ]) x (x.set r (k + 1)) 1 := by
  have h := ExecWithin.bin (w := w) (x := x) (f := .add) (d := r) (i := r) (j := cOne)
    (by simpa [BinOp.eval, hr, hx.hcOne] using hf)
  simpa [BinOp.eval, hr, hx.hcOne] using h

theorem exec_zero_reg {inst : CostFlowInstance} (w : ℕ) {x : Data 38}
    (hx : CtxInv inst x) (r : Fin 38) :
    ExecWithin (B := .standard) w (ram[ r ← cZero ]) x (x.set r 0) 1 := by
  simpa only [hx.hcZero] using ExecWithin.copy (B := .standard) (w := w) (x := x) (d := r)
    (s := cZero)

theorem exec_loop_2d {inst : CostFlowInstance} (w : ℕ) (hw : Fits w inst.wordBound)
    {rLim : Fin 38} {bound : ℕ} (hbound : bound ≤ inst.n + 1)
    (cellBody : Code .standard 38) (stepB : ℕ)
    (P : ℕ → ℕ → Data 38 → Prop)
    (hctx : ∀ ku kv s, P ku kv s → CtxInv inst s)
    (hlim : ∀ ku kv s, P ku kv s → s.regs rLim = bound)
    (hinit_u : ∀ s, P 0 0 s → P 0 0 (s.set rU 0))
    (hinit_v : ∀ ku s, ku < bound → s.regs rU = ku → P ku 0 s → P ku 0 (s.set rV 0))
    (hstep : ∀ ku kv s, ku < bound → kv < bound → s.regs rU = ku → s.regs rV = kv → P ku kv s →
      ∃ s', ExecWithin w cellBody s s' stepB ∧ P ku (kv + 1) s' ∧
        s'.regs rU = ku ∧ s'.regs rV = kv + 1)
    (hrow : ∀ ku s, ku < bound → s.regs rU = ku → P ku bound s → P (ku + 1) 0 (s.set rU (ku + 1)))
    {x : Data 38} (hxP : P 0 0 x) :
    ∃ y, ExecWithin w (loop2DCode rLim cellBody) x y
        (bound * (bound * (stepB + 2) + 6) + 3) ∧ P bound 0 y := by
  have hu0 := exec_zero_reg w (hctx 0 0 x hxP) rU
  obtain ⟨y, hy_ex, hyP⟩ :=
    exec_loop_count_zero w
      ((ram[ rV ← cZero ]).seq ((Code.loop (.lt rV rLim) cellBody).seq (ram[ rU ← rU + cOne ])))
      rU (bound * (stepB + 2) + 4) (fun ku s => P ku 0 s)
      (fun s ku h => hlim ku 0 s h)
      (fun ku s hult hku hsP => by
        have hv0 := exec_zero_reg w (hctx ku 0 s hsP) rV
        obtain ⟨t₁, ht₁_ex, ht₁_P, ht₁_u⟩ :=
          exec_loop_count_zero w cellBody rV stepB
            (fun kv t => P ku kv t ∧ t.regs rU = ku)
            (fun t kv h => hlim ku kv t h.1)
            (fun kv t hvlt hkv ⟨htP, htu⟩ => by
              obtain ⟨t', ht'ex, ht'P, ht'u, ht'v⟩ := hstep ku kv t hult hvlt htu hkv htP
              exact ⟨t', ht'ex, ⟨ht'P, ht'u⟩, ht'v⟩)
            (x := s.set rV 0) (by simp) ⟨hinit_v ku s hult hku hsP, by wram_simp [hku]⟩
        have hinc := exec_inc_reg (hctx ku bound t₁ ht₁_P) rU ht₁_u
          (fits_addr_of_le_2n hw (by omega))
        exact ⟨t₁.set rU (ku + 1), (hv0.seq (ht₁_ex.seq hinc)).mono (by omega),
          hrow ku t₁ hult ht₁_u ht₁_P, by wram_simp⟩)
      (x := x.set rU 0) (by simp) (hinit_u x hxP)
  have hbud : 1 + (bound * (bound * (stepB + 2) + 4 + 2) + 2) =
      bound * (bound * (stepB + 2) + 6) + 3 := by
    rw [Nat.add_assoc (bound * (stepB + 2)) 4 2]
    omega
  exact ⟨y, (hu0.seq hy_ex).mono hbud.le, hyP⟩

theorem triple_write_step {m : ℕ → ℕ} {b1 b2 b3 L k v1 v2 v3 : ℕ}
    {f1 f2 f3 : ℕ → ℕ} (hk : k < L)
    (h12 : ∀ a b, a < L → b < L → b1 + a ≠ b2 + b)
    (h13 : ∀ a b, a < L → b < L → b1 + a ≠ b3 + b)
    (h23 : ∀ a b, a < L → b < L → b2 + a ≠ b3 + b)
    (hprev : ∀ i < k, m (b1 + i) = f1 i ∧ m (b2 + i) = f2 i ∧ m (b3 + i) = f3 i)
    (hk1 : v1 = f1 k) (hk2 : v2 = f2 k) (hk3 : v3 = f3 k) (i : ℕ) (hi : i < k + 1) :
    Function.update (Function.update (Function.update m (b1 + k) v1) (b2 + k) v2)
        (b3 + k) v3 (b1 + i) = f1 i ∧
      Function.update (Function.update (Function.update m (b1 + k) v1) (b2 + k) v2)
        (b3 + k) v3 (b2 + i) = f2 i ∧
      Function.update (Function.update (Function.update m (b1 + k) v1) (b2 + k) v2)
        (b3 + k) v3 (b3 + i) = f3 i := by
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | hik
  · obtain ⟨hp1, hp2, hp3⟩ := hprev i hi'
    refine ⟨?_, ?_, ?_⟩
    · update_simp [h13 i k (by omega) hk, h12 i k (by omega) hk]
      exact hp1
    · update_simp [h23 i k (by omega) hk, h12 k i hk (by omega)]
      exact hp2
    · update_simp [h23 k i hk (by omega), h13 k i hk (by omega)]
      exact hp3
  · subst hik
    refine ⟨?_, ?_, ?_⟩
    · update_simp [h13 i i hk hk, h12 i i hk hk]
      exact hk1
    · update_simp [h23 i i hk hk]
      exact hk2
    · update_simp
      exact hk3

theorem setupCode_spec (inst : CostFlowInstance) {w : ℕ} (hw : Fits w inst.wordBound) :
    ∃ y, ExecWithin w setupCode (Data.init inst.encode) y 17 ∧ CtxInv inst y := by
  have h1 : 2 + inst.n * inst.n = inCostAddr inst.n := rfl
  have h2 : inCostAddr inst.n + inst.n * inst.n = inBalAddr inst.n := by
    unfold inCostAddr inBalAddr
    ring
  have h3 : inBalAddr inst.n + inst.n = capAddr inst.n := rfl
  have h4 : capAddr inst.n + (inst.n + 1) * (inst.n + 1) = scCostAddr inst.n := rfl
  have h5 : scCostAddr inst.n + (inst.n + 1) * (inst.n + 1) = flowAddr inst.n := rfl
  have h6 : flowAddr inst.n + (inst.n + 1) * (inst.n + 1) = exAddr inst.n := rfl
  have h7 : exAddr inst.n + (inst.n + 1) = piAddr inst.n := rfl
  have h8 : piAddr inst.n + (inst.n + 1) = curAddr inst.n := rfl
  have h9 : curAddr inst.n + (inst.n + 1) = ordAddr inst.n := rfl
  have h10 : ordAddr inst.n + (inst.n + 1) = outAddr inst.n := rfl
  have _ := fits_addr hw le_rfl
  have hf_ic : Fits w (inCostAddr inst.n) := fits_le_out_end hw (by wram_omega)
  have hf_ib : Fits w (inBalAddr inst.n) := fits_le_out_end hw (by wram_omega)
  wram_exec [setupCode, init_mem_n inst, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hf_ic, hf_ib,
    (by simpa using fits_capAddr_add hw (Nat.zero_le _) : Fits w (capAddr inst.n)),
    (by simpa using fits_scCostAddr_add hw (Nat.zero_le _) : Fits w (scCostAddr inst.n)),
    (by simpa using fits_flowAddr_add hw (Nat.zero_le _) : Fits w (flowAddr inst.n)),
    (by simpa using fits_exAddr_add hw (Nat.zero_le _) : Fits w (exAddr inst.n)),
    (by simpa using fits_piAddr_add hw (Nat.zero_le _) : Fits w (piAddr inst.n)),
    (by simpa using fits_curAddr_add hw (Nat.zero_le _) : Fits w (curAddr inst.n)),
    (by simpa using fits_ordAddr_add hw (Nat.zero_le _) : Fits w (ordAddr inst.n)),
    (by simpa using fits_outAddr_add hw (Nat.zero_le _) : Fits w (outAddr inst.n))]
  exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp [h1], by wram_simp [h1, h2], by wram_simp [h1, h2, h3],
    by wram_simp [h1, h2, h3, h4], by wram_simp [h1, h2, h3, h4, h5],
    by wram_simp [h1, h2, h3, h4, h5, h6], by wram_simp [h1, h2, h3, h4, h5, h6, h7],
    by wram_simp [h1, h2, h3, h4, h5, h6, h7, h8],
    by wram_simp [h1, h2, h3, h4, h5, h6, h7, h8, h9],
    by wram_simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10], fun _ _ => rfl⟩

theorem zeroNOutCode_spec (inst : CostFlowInstance) {w : ℕ} (hw : Fits w inst.wordBound)
    {x : Data 38} (hx : CtxInv inst x) :
    ∃ y, ExecWithin w zeroNOutCode x y 3 ∧ CtxInv inst y ∧
      outputList y.mem (y.regs outBase) = [1] := by
  have hf_o1 : Fits w (outAddr inst.n + 1) := fits_outAddr_add hw (by omega)
  wram_exec [zeroNOutCode, hx.houtBase, hx.hcOne, hf_o1]
  have hy_ctx : CtxInv inst
      (((x.write (outAddr inst.n) 1).set rAddr (outAddr inst.n + 1)).write
        (outAddr inst.n + 1) 1) := by
    ctxPreserve
  refine ⟨hy_ctx, ?_⟩
  rw [hy_ctx.houtBase, outputList_eq_iff]
  refine ⟨?_, fun i => ?_⟩
  · simp [Data.write_mem_of_ne (by omega : outAddr inst.n ≠ outAddr inst.n + 1),
      Data.write_mem_self]
  · simp [Block.read, Data.write_mem_self]

theorem infeasOutCode_spec (inst : CostFlowInstance) {w : ℕ} {x : Data 38}
    (hx : CtxInv inst x) :
    ∃ y, ExecWithin w infeasOutCode x y 1 ∧ CtxInv inst y ∧
      outputList y.mem (y.regs outBase) = [] := by
  wram_exec [infeasOutCode, hx.houtBase, hx.hcZero]
  have hy_ctx : CtxInv inst (x.write (outAddr inst.n) 0) := by
    ctxPreserve
  refine ⟨hy_ctx, ?_⟩
  rw [hy_ctx.houtBase, outputList_eq_iff]
  exact ⟨Data.write_mem_self _ _ _, fun i => Fin.elim0 i⟩

end Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal
