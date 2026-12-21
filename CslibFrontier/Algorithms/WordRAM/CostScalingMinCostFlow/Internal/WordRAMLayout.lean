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

private theorem ne_add_of_lt_add {x d a b : ℕ} (ha : a < d) : x + a ≠ (x + d) + b :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left ha x) (Nat.le_add_right (x + d) b))

private theorem ne_add_of_lt_add2 {x d₁ d₂ a b : ℕ} (ha : a < d₁) :
    x + a ≠ ((x + d₁) + d₂) + b :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left ha x)
    (Nat.le_trans (Nat.le_add_right (x + d₁) d₂) (Nat.le_add_right _ b)))

theorem cap_ne_scCost {n a b : ℕ} (ha : a < (n + 1) * (n + 1)) :
    capAddr n + a ≠ scCostAddr n + b :=
  ne_add_of_lt_add ha

theorem cap_ne_flow {n a b : ℕ} (ha : a < (n + 1) * (n + 1)) :
    capAddr n + a ≠ flowAddr n + b :=
  ne_add_of_lt_add2 ha

theorem scCost_ne_flow {n a b : ℕ} (ha : a < (n + 1) * (n + 1)) :
    scCostAddr n + a ≠ flowAddr n + b :=
  ne_add_of_lt_add ha

theorem ex_ne_cur {n a b : ℕ} (ha : a < n + 1) :
    exAddr n + a ≠ curAddr n + b :=
  ne_add_of_lt_add2 ha

theorem ex_ne_ord {n a b : ℕ} (ha : a < n + 1) :
    exAddr n + a ≠ ordAddr n + b :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left ha (exAddr n))
    (Nat.le_trans (Nat.le_add_right (piAddr n) _)
      (Nat.le_trans (Nat.le_add_right (curAddr n) _) (Nat.le_add_right (ordAddr n) b))))

theorem cur_ne_ord {n a b : ℕ} (ha : a < n + 1) :
    curAddr n + a ≠ ordAddr n + b :=
  ne_add_of_lt_add ha

theorem flow_ne_ex {n a b : ℕ} (ha : a < (n + 1) * (n + 1)) :
    flowAddr n + a ≠ exAddr n + b :=
  ne_add_of_lt_add ha

theorem pi_ne_cur {n a b : ℕ} (ha : a < n + 1) :
    piAddr n + a ≠ curAddr n + b :=
  ne_add_of_lt_add ha

theorem pi_ne_ord {n a b : ℕ} (ha : a < n + 1) :
    piAddr n + a ≠ ordAddr n + b :=
  ne_add_of_lt_add2 ha

theorem capAddr_le_scCostAddr (n : ℕ) (k : ℕ := 0) : capAddr n ≤ scCostAddr n + k :=
  (Nat.le_add_right (capAddr n) _).trans (Nat.le_add_right _ k)

theorem capAddr_le_flowAddr (n : ℕ) (k : ℕ := 0) : capAddr n ≤ flowAddr n + k :=
  (capAddr_le_scCostAddr n _).trans (Nat.le_add_right _ k)

theorem capAddr_le_exAddr (n : ℕ) (k : ℕ := 0) : capAddr n ≤ exAddr n + k :=
  (capAddr_le_flowAddr n _).trans (Nat.le_add_right _ k)

theorem capAddr_le_piAddr (n : ℕ) (k : ℕ := 0) : capAddr n ≤ piAddr n + k :=
  (capAddr_le_exAddr n _).trans (Nat.le_add_right _ k)

theorem capAddr_le_curAddr (n : ℕ) (k : ℕ := 0) : capAddr n ≤ curAddr n + k :=
  (capAddr_le_piAddr n _).trans (Nat.le_add_right _ k)

theorem capAddr_le_ordAddr (n : ℕ) (k : ℕ := 0) : capAddr n ≤ ordAddr n + k :=
  (capAddr_le_curAddr n _).trans (Nat.le_add_right _ k)

theorem capAddr_le_outAddr (n : ℕ) (k : ℕ := 0) : capAddr n ≤ outAddr n + k :=
  (capAddr_le_ordAddr n _).trans (Nat.le_add_right _ k)

theorem flowAddr_le_exAddr (n : ℕ) (k : ℕ := 0) : flowAddr n ≤ exAddr n + k :=
  (Nat.le_add_right (flowAddr n) _).trans (Nat.le_add_right _ k)

theorem exAddr_le_piAddr (n : ℕ) (k : ℕ := 0) : exAddr n ≤ piAddr n + k :=
  (Nat.le_add_right (exAddr n) _).trans (Nat.le_add_right _ k)

theorem exAddr_le_curAddr (n : ℕ) (k : ℕ := 0) : exAddr n ≤ curAddr n + k :=
  (exAddr_le_piAddr n _).trans (Nat.le_add_right _ k)

theorem exAddr_le_ordAddr (n : ℕ) (k : ℕ := 0) : exAddr n ≤ ordAddr n + k :=
  (exAddr_le_curAddr n _).trans (Nat.le_add_right _ k)

theorem exAddr_le_outAddr (n : ℕ) (k : ℕ := 0) : exAddr n ≤ outAddr n + k :=
  (exAddr_le_ordAddr n _).trans (Nat.le_add_right _ k)

theorem piAddr_le_curAddr (n : ℕ) (k : ℕ := 0) : piAddr n ≤ curAddr n + k :=
  (Nat.le_add_right (piAddr n) _).trans (Nat.le_add_right _ k)

theorem piAddr_le_ordAddr (n : ℕ) (k : ℕ := 0) : piAddr n ≤ ordAddr n + k :=
  (piAddr_le_curAddr n _).trans (Nat.le_add_right _ k)

theorem curAddr_le_ordAddr (n : ℕ) (k : ℕ := 0) : curAddr n ≤ ordAddr n + k :=
  (Nat.le_add_right (curAddr n) _).trans (Nat.le_add_right _ k)

theorem curAddr_le_outAddr (n : ℕ) (k : ℕ := 0) : curAddr n ≤ outAddr n + k :=
  (curAddr_le_ordAddr n _).trans (Nat.le_add_right _ k)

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
  rw [Nat.add_comm 2 k, Data.init_mem_succ]
  simp only [CostFlowInstance.encode, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]

private theorem init_mem_cap (inst : CostFlowInstance) (u v : Fin inst.n) :
    (Data.init inst.encode : Data 38).mem (2 + (u.val * inst.n + v.val)) = inst.cap u v := by
  rw [init_mem_encode_tail]
  have hlt := (List.length_flatMap_finRange (n := inst.n) (f := inst.cap)).symm ▸
    List.mul_add_lt_sq u.isLt v.isLt
  rw [List.getElem?_append_left (List.length_append ▸ hlt.trans_le (Nat.le_add_right _ _)),
    List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact List.getElem_flatMap_finRange inst.cap u v hlt

private theorem init_mem_cost (inst : CostFlowInstance) (u v : Fin inst.n) :
    (Data.init inst.encode : Data 38).mem (inCostAddr inst.n + (u.val * inst.n + v.val)) =
      Signed.encode (inst.cost u v) := by
  rw [inCostAddr, Nat.add_assoc, init_mem_encode_tail]
  have hlt := (List.length_flatMap_finRange (n := inst.n)
    (f := fun a b => Signed.encode (inst.cost a b))).symm ▸ List.mul_add_lt_sq u.isLt v.isLt
  have hlen1 := List.length_flatMap_finRange (n := inst.n) (f := inst.cap)
  rw [List.getElem?_append_left (List.length_append ▸ hlen1.symm ▸ Nat.add_lt_add_left hlt _),
    List.getElem?_append_right (hlen1 ▸ Nat.le_add_right _ _), hlen1, Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hlt, Option.getD_some]
  exact List.getElem_flatMap_finRange (fun a b => Signed.encode (inst.cost a b)) u v hlt

private theorem init_mem_bal (inst : CostFlowInstance) (v : Fin inst.n) :
    (Data.init inst.encode : Data 38).mem (inBalAddr inst.n + v.val) =
      Signed.encode (inst.balance v) := by
  rw [inBalAddr, Nat.add_assoc, init_mem_encode_tail]
  have h12 : (((List.finRange inst.n).flatMap fun a => (List.finRange inst.n).map fun b =>
      inst.cap a b) ++ ((List.finRange inst.n).flatMap fun a => (List.finRange inst.n).map fun b =>
      Signed.encode (inst.cost a b))).length = 2 * inst.n * inst.n := by
    rw [List.length_append, List.length_flatMap_finRange, List.length_flatMap_finRange,
      ← Nat.two_mul, Nat.mul_assoc]
  rw [List.getElem?_append_right (h12 ▸ Nat.le_add_right _ _), h12, Nat.add_sub_cancel_left,
    List.getElem?_map, List.getElem?_eq_getElem (by simp [v.isLt]), List.getElem_finRange]
  rfl

private theorem wordBound_ge_addr (inst : CostFlowInstance) :
    16 * (inst.n + 1) ^ 2 + 32 ≤ inst.wordBound :=
  Nat.add_le_add_right
    ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)) 32

end InitMemAndFits

section FitsLemmas

variable {inst : CostFlowInstance} {w : ℕ}

theorem fits_addr (hw : Fits w inst.wordBound) {a : ℕ} (ha : a ≤ 16 * (inst.n + 1) ^ 2 + 32) :
    Fits w a :=
  hw.of_le (ha.trans (wordBound_ge_addr inst))

private theorem width_ge_six (hw : Fits w inst.wordBound) : 6 ≤ w := by
  have h32 : 32 < 2 ^ w := hw.of_le (Nat.le_add_left 32 _)
  exact Nat.le_of_not_lt fun hlt =>
    Nat.not_lt_of_ge (Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.le_of_lt_succ hlt)) h32

private theorem signed_fits_of_eight_mul (hw : Fits w inst.wordBound) {z : ℤ}
    (hz : 8 * (z.natAbs + 1) ≤ inst.wordBound) : GenericRAM.Signed.Fits (w - 2) z := by
  have hw6 := width_ge_six hw
  have hpow : 2 ^ w = 8 * 2 ^ (w - 2 - 1) := by
    have heq : w = (w - 2 - 1) + 3 := by
      rw [Nat.sub_sub, Nat.sub_add_cancel (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hw6)]
    conv_lhs => rw [heq, pow_add]
    exact Nat.mul_comm _ 8
  have hlt8 : 8 * (z.natAbs + 1) < 8 * 2 ^ (w - 2 - 1) := hpow ▸ hw.of_le hz
  have habs_lt : z.natAbs < 2 ^ (w - 2 - 1) :=
    Nat.lt_of_succ_le (Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left hlt8))
  exact GenericRAM.Signed.Fits.of_natAbs_le
    (show GenericRAM.Signed.Fits (w - 2) ((z.natAbs : ℕ) : ℤ) from
      ⟨Nat.le_sub_of_add_le (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hw6),
        le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)) (Int.natCast_nonneg _),
        by exact_mod_cast habs_lt⟩) le_rfl

private theorem twelve_add_14_le {n : ℕ} (hn : 0 < n) : 12 * n + 14 ≤ 24 * n + 2 := by
  rw [show 24 * n = 12 * n + 12 * n by rw [← Nat.add_mul], Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.le_mul_of_pos_right 12 hn) 2) (12 * n)

theorem signed_fits_cost_bound (hw : Fits w inst.wordBound) (hn : 0 < inst.n) {z : ℤ}
    (hz : z.natAbs ≤ (12 * inst.n + 14) * (inst.n + 2) * (inst.maxAbsCost + 1)) :
    GenericRAM.Signed.Fits (w - 2) z := by
  refine signed_fits_of_eight_mul hw ?_
  have hC : (24 * inst.n + 2) * (inst.n + 2) * (inst.maxAbsCost + 1) + 1 ≤
      (24 * inst.n + 2) * (inst.n + 2) * (inst.maxAbsCost + 2) :=
    Nat.mul_succ _ _ ▸ Nat.add_le_add_left (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) _
  have hD := Nat.mul_le_mul_left 8 ((Nat.add_le_add_right (hz.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (twelve_add_14_le hn)))) 1).trans hC)
  rw [← Nat.mul_assoc, ← Nat.mul_assoc] at hD
  exact hD.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem signed_fits_ex_bound (hw : Fits w inst.wordBound) {z : ℤ}
    (hz : z.natAbs ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap) :
    GenericRAM.Signed.Fits (w - 2) z := by
  refine signed_fits_of_eight_mul hw ((?_ : 8 * (z.natAbs + 1) ≤
    16 * (inst.n + 1) ^ 2 * (inst.maxCap + 2)).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_comm (16 * (inst.n + 1) ^ 2) 2,
    ← Nat.mul_assoc]
  exact Nat.add_le_add (by simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_left 8 hz)
    ((Nat.le_of_ble_eq_true rfl).trans (Nat.le_mul_of_pos_right 32
      (Nat.one_le_pow 2 _ (Nat.succ_pos _))))

theorem fits_val_of_ex_bound (hw : Fits w inst.wordBound) {k : ℕ}
    (hk : k ≤ 4 * (inst.n + 1) ^ 2 * inst.maxCap + 2) : Fits w k :=
  hw.of_le (hk.trans (Nat.add_le_add ((Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.le_of_ble_eq_true rfl)) (Nat.le_add_right _ 2)).trans
    (Nat.le_add_left _ _)) (Nat.le_of_ble_eq_true rfl)))

theorem fits_val_of_cost_bound (hw : Fits w inst.wordBound) (hn : 0 < inst.n) {k : ℕ}
    (hk : k ≤ 2 * (12 * inst.n + 14) * (inst.n + 2) * (inst.maxAbsCost + 1) + 2) :
    Fits w k :=
  hw.of_le (hk.trans (Nat.add_le_add ((Nat.mul_le_mul (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (Nat.le_of_ble_eq_true rfl) (twelve_add_14_le hn))) (Nat.le_succ _)).trans
    (Nat.le_add_right _ _)) (Nat.le_of_ble_eq_true rfl)))

theorem exec_signedAdd_w (hw : Fits w inst.wordBound) {a b : ℤ}
    (ha : GenericRAM.Signed.Fits (w - 2) a) (hb : GenericRAM.Signed.Fits (w - 2) b)
    (x : Data 38) (hxa : x.regs Signed.left = Signed.encode a)
    (hxb : x.regs Signed.right = Signed.encode b) :
    ∃ y, ExecWithin w Signed.add x y 15 ∧
      y.regs Signed.result = Signed.encode (a + b) ∧ Signed.Frame x y := by
  obtain ⟨y, hy_ex, hy_res, hy_fr⟩ := Signed.exec_add ha hb x hxa hxb
  exact ⟨y, Nat.sub_add_cancel ((Nat.le_of_ble_eq_true rfl : 2 ≤ 6).trans (width_ge_six hw)) ▸
    hy_ex, hy_res, hy_fr⟩

theorem exec_signedSub_w (hw : Fits w inst.wordBound) {a b : ℤ}
    (ha : GenericRAM.Signed.Fits (w - 2) a) (hb : GenericRAM.Signed.Fits (w - 2) b)
    (x : Data 38) (hxa : x.regs Signed.left = Signed.encode a)
    (hxb : x.regs Signed.right = Signed.encode b) :
    ∃ y, ExecWithin w Signed.subtract x y 17 ∧
      y.regs Signed.result = Signed.encode (a - b) ∧ Signed.Frame x y := by
  obtain ⟨y, hy_ex, hy_res, hy_fr⟩ := Signed.exec_subtract ha hb x hxa hxb
  exact ⟨y, Nat.sub_add_cancel ((Nat.le_of_ble_eq_true rfl : 2 ≤ 6).trans (width_ge_six hw)) ▸
    hy_ex, hy_res, hy_fr⟩

private theorem outAddr_add_le (n : ℕ) :
    outAddr n + (n * n + n + 4) ≤ 16 * (n + 1) ^ 2 + 32 := by
  set S := (n + 1) * (n + 1)
  have hsq : n * n ≤ S := Nat.mul_le_mul (Nat.le_succ n) (Nat.le_succ n)
  have hn1 : n + 1 ≤ S := Nat.le_mul_of_pos_right (n + 1) (Nat.succ_pos n)
  have h2n : 2 * n * n = 2 * (n * n) := Nat.mul_assoc 2 n n
  change 2 + 2 * n * n + n + S + S + S + (n + 1) + (n + 1) + (n + 1) + (n + 1) +
      (n * n + n + 4) ≤ 16 * (n + 1) ^ 2 + 32
  rw [h2n, Nat.pow_two]
  omega

theorem fits_addr_of_le_2n (hw : Fits w inst.wordBound) {k : ℕ} (hk : k ≤ 2 * inst.n + 2) :
    Fits w k := by
  refine fits_addr hw (hk.trans ((?_ : 2 * inst.n + 2 ≤ 16 * (inst.n + 1) ^ 2).trans
    (Nat.le_add_right _ 32)))
  rw [Nat.pow_two, show 2 * inst.n + 2 = 2 * (inst.n + 1) by rw [Nat.mul_add, Nat.mul_one]]
  exact Nat.mul_le_mul (Nat.le_of_ble_eq_true rfl) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem fits_of_le_succ_n (hw : Fits w inst.wordBound) {k : ℕ} (hk : k ≤ inst.n + 1) :
    Fits w k :=
  fits_addr_of_le_2n hw (hk.trans ((Nat.add_le_add_right
    (Nat.le_mul_of_pos_left inst.n (Nat.succ_pos 1)) 1).trans (Nat.le_succ _)))

theorem fits_addr_of_le_sq (hw : Fits w inst.wordBound) {k : ℕ}
    (hk : k ≤ (inst.n + 1) * (inst.n + 1)) : Fits w k :=
  fits_addr hw (hk.trans ((Nat.pow_two (inst.n + 1)).symm ▸
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos 15)).trans (Nat.le_add_right _ 32)))

private theorem fits_le_out_end (hw : Fits w inst.wordBound) {a : ℕ}
    (ha : a ≤ outAddr inst.n + (inst.n * inst.n + inst.n + 4)) : Fits w a :=
  fits_addr hw (ha.trans (outAddr_add_le inst.n))

theorem fits_outAddr_add (hw : Fits w inst.wordBound) {k : ℕ}
    (hk : k ≤ inst.n * inst.n + inst.n + 4) : Fits w (outAddr inst.n + k) :=
  fits_le_out_end hw (Nat.add_le_add_left hk (outAddr inst.n))

theorem fits_ordAddr_add (hw : Fits w inst.wordBound) {k : ℕ} (hk : k ≤ inst.n + 1) :
    Fits w (ordAddr inst.n + k) :=
  (fits_outAddr_add hw (Nat.zero_le _)).of_le
    ((Nat.add_le_add_left hk _).trans (Nat.le_add_right _ _))

theorem fits_curAddr_add (hw : Fits w inst.wordBound) {k : ℕ} (hk : k ≤ inst.n + 1) :
    Fits w (curAddr inst.n + k) :=
  (fits_ordAddr_add hw (Nat.zero_le _)).of_le
    ((Nat.add_le_add_left hk _).trans (Nat.le_add_right _ _))

theorem fits_piAddr_add (hw : Fits w inst.wordBound) {k : ℕ} (hk : k ≤ inst.n + 1) :
    Fits w (piAddr inst.n + k) :=
  (fits_curAddr_add hw (Nat.zero_le _)).of_le
    ((Nat.add_le_add_left hk _).trans (Nat.le_add_right _ _))

theorem fits_exAddr_add (hw : Fits w inst.wordBound) {k : ℕ} (hk : k ≤ inst.n + 1) :
    Fits w (exAddr inst.n + k) :=
  (fits_piAddr_add hw (Nat.zero_le _)).of_le
    ((Nat.add_le_add_left hk _).trans (Nat.le_add_right _ _))

theorem fits_flowAddr_add (hw : Fits w inst.wordBound) {k : ℕ}
    (hk : k ≤ (inst.n + 1) * (inst.n + 1)) : Fits w (flowAddr inst.n + k) :=
  (fits_exAddr_add hw (Nat.zero_le _)).of_le
    ((Nat.add_le_add_left hk _).trans (Nat.le_add_right _ _))

theorem fits_scCostAddr_add (hw : Fits w inst.wordBound) {k : ℕ}
    (hk : k ≤ (inst.n + 1) * (inst.n + 1)) : Fits w (scCostAddr inst.n + k) :=
  (fits_flowAddr_add hw (Nat.zero_le _)).of_le
    ((Nat.add_le_add_left hk _).trans (Nat.le_add_right _ _))

theorem fits_capAddr_add (hw : Fits w inst.wordBound) {k : ℕ}
    (hk : k ≤ (inst.n + 1) * (inst.n + 1)) : Fits w (capAddr inst.n + k) :=
  (fits_scCostAddr_add hw (Nat.zero_le _)).of_le
    ((Nat.add_le_add_left hk _).trans (Nat.le_add_right _ _))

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
    (hm : ∀ a < capAddr inst.n, y.mem a = x.mem a) : CtxInv inst y :=
  let h (r : Fin 38) (h1 : Nat.ble 9 r.val = true) (h2 : Nat.ble r.val 22 = true) :=
    hr r (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2)
  ⟨(h cZero rfl rfl).trans hx.hcZero, (h cOne rfl rfl).trans hx.hcOne,
    (h cTwo rfl rfl).trans hx.hcTwo, (h rNOrig rfl rfl).trans hx.hrNOrig,
    (h rInCost rfl rfl).trans hx.hrInCost, (h rInBal rfl rfl).trans hx.hrInBal,
    (h baseCap rfl rfl).trans hx.hbaseCap, (h baseScCost rfl rfl).trans hx.hbaseScCost,
    (h baseFlow rfl rfl).trans hx.hbaseFlow, (h baseEx rfl rfl).trans hx.hbaseEx,
    (h basePi rfl rfl).trans hx.hbasePi, (h baseCur rfl rfl).trans hx.hbaseCur,
    (h baseOrd rfl rfl).trans hx.hbaseOrd, (h outBase rfl rfl).trans hx.houtBase,
    fun a ha => (hm a ha).trans (hx.mem_input a ha)⟩

theorem CtxInv.set {inst : CostFlowInstance} {x : Data 38} (hx : CtxInv inst x)
    {r : Fin 38} (hr : r.val < 9 ∨ 23 ≤ r.val) (v : ℕ) : CtxInv inst (x.set r v) :=
  hx.of_regs_mem (fun i hi1 hi2 => Data.set_regs_of_ne (fun heq => by
    subst heq
    exact hr.elim (Nat.not_lt_of_ge hi1) (Nat.not_lt_of_ge hi2)) v) (fun _ _ => rfl)

theorem CtxInv.write_ge {inst : CostFlowInstance} {x : Data 38} (hx : CtxInv inst x)
    {a : ℕ} (ha : capAddr inst.n ≤ a) (v : ℕ) : CtxInv inst (x.write a v) :=
  hx.of_regs_mem (fun _ _ _ => rfl) fun _ hb =>
    Data.write_mem_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hb ha)) _

theorem CtxInv.of_delimit {inst : CostFlowInstance} {x y : Data 38} (hx : CtxInv inst x)
    (hfr : Signed.Frame x y) : CtxInv inst y :=
  hx.of_regs_mem (fun i hi1 _ => hfr.2 i (Or.inr hi1)) fun a _ => congrFun hfr.1 a

/-- Discharge `CtxInv inst _` across chains of scratch/mutable `Data.set` and workspace
`Data.write` updates, closing `capAddr inst.n ≤ a` side goals from the local context. -/
scoped macro "ctxPreserve" : tactic =>
  `(tactic| repeat first
    | assumption
    | (refine CtxInv.set ?_ (Or.inr (Nat.le_of_ble_eq_true rfl)) _)
    | (refine CtxInv.set ?_ (Or.inl (Nat.le_of_ble_eq_true rfl)) _)
    | (refine CtxInv.write_ge ?_ (by assumption) _))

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
    | (refine RegFrame.set ?_ (List.mem_of_elem_eq_true rfl) _)
    | (refine RegFrame.write ?_ _ _))

theorem RegFrame.of_signedFrame {x y : Data 38} (h : Signed.Frame x y) :
    RegFrame signedScratchRegs x y := fun r hr =>
  h.2 r (Or.inr (Nat.le_of_not_lt fun hlt => hr (by
    rcases r with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _, hv⟩ <;>
      first
      | exact absurd hlt (Nat.not_lt_of_ge (Nat.le_add_left 9 _))
      | (repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem))))

theorem RegFrame.ctxInv {inst : CostFlowInstance} {S : List (Fin 38)} {x y : Data 38}
    (hx : CtxInv inst x) (hfr : RegFrame S x y)
    (hm : ∀ a < capAddr inst.n, y.mem a = x.mem a)
    (hdisj : ∀ r ∈ S, r.val < 9 ∨ 23 ≤ r.val := by decide) : CtxInv inst y :=
  hx.of_regs_mem (fun i hi1 hi2 => hfr i fun hmem =>
    (hdisj i hmem).elim (Nat.not_lt_of_ge hi1) (Nat.not_lt_of_ge hi2)) hm

theorem notMem {r : Fin 38} {S : List (Fin 38)} (h : List.elem r S = false) : r ∉ S :=
  fun hm => Bool.false_ne_true (h.symm.trans (List.elem_eq_true_of_mem hm))

theorem subMem {S₁ S₂ : List (Fin 38)} (h : S₁.all (fun x => List.elem x S₂) = true) :
    ∀ r ∈ S₁, r ∈ S₂ :=
  fun r hr => List.mem_of_elem_eq_true (List.all_eq_true.mp h r hr)

theorem disjCtx {S : List (Fin 38)}
    (h : S.all (fun x => Nat.ble (x.val + 1) 9 || Nat.ble 23 x.val) = true) :
    ∀ r ∈ S, r.val < 9 ∨ 23 ≤ r.val :=
  fun r hr =>
    (Bool.or_eq_true _ _).mp (List.all_eq_true.mp h r hr) |>.imp
      Nat.le_of_ble_eq_true Nat.le_of_ble_eq_true

private theorem input_cell_lt_capAddr {n : ℕ} (u v : Fin n) :
    2 + (u.val * n + v.val) < capAddr n ∧ inCostAddr n + (u.val * n + v.val) < capAddr n := by
  have hcap : capAddr n = inCostAddr n + (n * n + n) := by
    change 2 + 2 * n * n + n = (2 + n * n) + (n * n + n)
    rw [Nat.mul_assoc 2, Nat.two_mul, ← Nat.add_assoc 2 (n * n), Nat.add_assoc (2 + n * n)]
  have hlt2 : inCostAddr n + (u.val * n + v.val) < capAddr n := hcap ▸
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (List.mul_add_lt_sq u.isLt v.isLt) (inCostAddr n))
      (Nat.add_le_add_left (Nat.le_add_right _ n) _)
  exact ⟨Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_add_right 2 _) _) hlt2, hlt2⟩

theorem CtxInv.mem_cap {inst : CostFlowInstance} {x : Data 38} (hx : CtxInv inst x)
    (u v : Fin inst.n) : x.mem (2 + (u.val * inst.n + v.val)) = inst.cap u v :=
  (hx.mem_input _ (input_cell_lt_capAddr u v).1).trans (init_mem_cap inst u v)

theorem CtxInv.mem_cost {inst : CostFlowInstance} {x : Data 38} (hx : CtxInv inst x)
    (u v : Fin inst.n) :
    x.mem (inCostAddr inst.n + (u.val * inst.n + v.val)) = Signed.encode (inst.cost u v) :=
  (hx.mem_input _ (input_cell_lt_capAddr u v).2).trans (init_mem_cost inst u v)

theorem CtxInv.mem_bal {inst : CostFlowInstance} {x : Data 38} (hx : CtxInv inst x)
    (v : Fin inst.n) : x.mem (inBalAddr inst.n + v.val) = Signed.encode (inst.balance v) :=
  (hx.mem_input _ (Nat.add_lt_add_left v.isLt (inBalAddr inst.n))).trans (init_mem_bal inst v)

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
  exact ⟨fun u v => (hlt _ (Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left ((List.mul_add_lt_sq u.isLt v.isLt).trans_le hsq) (capAddr n))
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))).trans (hrep.hcap u v),
    fun u v => (hlt _ (Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left ((List.mul_add_lt_sq u.isLt v.isLt).trans_le hsq) (scCostAddr n))
      (Nat.le_add_right _ _))).trans (hrep.hcost u v),
    fun u v => (hlt _
      (Nat.add_lt_add_left ((List.mul_add_lt_sq u.isLt v.isLt).trans_le hsq)
        (flowAddr n))).trans (hrep.hflow u v)⟩

theorem exec_loop_count_zero (w : ℕ) {rLim : Fin 38} {bound : ℕ}
    (body : Code .standard 38) (rIdx : Fin 38) (stepB : ℕ)
    (P : ℕ → Data 38 → Prop)
    (hlim : ∀ s k, P k s → s.regs rLim = bound)
    (hstep : ∀ k (s : Data 38), k < bound → s.regs rIdx = k → P k s →
      ∃ s', ExecWithin w body s s' stepB ∧ P (k + 1) s' ∧ s'.regs rIdx = k + 1)
    {x : Data 38} (h0 : x.regs rIdx = 0) (hxP : P 0 x) :
    ∃ y, ExecWithin w (Code.loop (.lt rIdx rLim) body) x y (bound * (stepB + 2) + 2) ∧
      P bound y := by
  obtain ⟨y, hy_ex, hy_P, _⟩ := ExecWithin.loop_count P (fun s hs => hlim s _ hs)
    (fun s hs hlt => hstep (s.regs rIdx) s hlt rfl hs) (h0 ▸ Nat.zero_le _) (h0 ▸ hxP)
  exact ⟨y, by rwa [h0, Nat.sub_zero] at hy_ex, hy_P⟩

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
      rU (bound * (stepB + 2) + 4) (fun ku s => P ku 0 s) (fun s ku h => hlim ku 0 s h)
      (fun ku s hult hku hsP => by
        have hv0 := exec_zero_reg w (hctx ku 0 s hsP) rV
        obtain ⟨t₁, ht₁_ex, ht₁_P, ht₁_u⟩ :=
          exec_loop_count_zero w cellBody rV stepB (fun kv t => P ku kv t ∧ t.regs rU = ku)
            (fun t kv h => hlim ku kv t h.1)
            (fun kv t hvlt hkv ⟨htP, htu⟩ => by
              obtain ⟨t', ht'ex, ht'P, ht'u, ht'v⟩ := hstep ku kv t hult hvlt htu hkv htP
              exact ⟨t', ht'ex, ⟨ht'P, ht'u⟩, ht'v⟩)
            (x := s.set rV 0) (Data.set_regs_self _ _ _)
            ⟨hinit_v ku s hult hku hsP,
              (Data.set_regs_of_ne (Fin.ne_of_val_ne (Nat.ne_of_beq_eq_false rfl)) _).trans hku⟩
        have hinc := exec_inc_reg (hctx ku bound t₁ ht₁_P) rU ht₁_u
          (fits_of_le_succ_n hw ((Nat.succ_le_of_lt hult).trans hbound))
        exact ⟨t₁.set rU (ku + 1), (hv0.seq (ht₁_ex.seq hinc)).mono (by
          rw [Nat.add_comm 1, Nat.add_assoc, Nat.add_assoc]),
          hrow ku t₁ hult ht₁_u ht₁_P, Data.set_regs_self _ _ _⟩)
      (x := x.set rU 0) (Data.set_regs_self _ _ _) (hinit_u x hxP)
  exact ⟨y, (hu0.seq hy_ex).mono (by
    rw [Nat.add_assoc (bound * (stepB + 2)) 4 2, Nat.add_comm 1, Nat.add_assoc]), hyP⟩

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
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl
  · obtain ⟨hp1, hp2, hp3⟩ := hprev i hi'
    have hiL : i < L := Nat.lt_trans hi' hk
    have hik : ∀ b, b + i ≠ b + k := fun _ h => Nat.ne_of_lt hi' (Nat.add_left_cancel h)
    exact ⟨by rw [Function.update_of_ne (h13 i k hiL hk), Function.update_of_ne (h12 i k hiL hk),
        Function.update_of_ne (hik b1), hp1],
      by rw [Function.update_of_ne (h23 i k hiL hk), Function.update_of_ne (hik b2),
        Function.update_of_ne (Ne.symm (h12 k i hk hiL)), hp2],
      by rw [Function.update_of_ne (hik b3), Function.update_of_ne (Ne.symm (h23 k i hk hiL)),
        Function.update_of_ne (Ne.symm (h13 k i hk hiL)), hp3]⟩
  · exact ⟨by rw [Function.update_of_ne (h13 i i hk hk), Function.update_of_ne (h12 i i hk hk),
        Function.update_self, hk1],
      by rw [Function.update_of_ne (h23 i i hk hk), Function.update_self, hk2],
      by rw [Function.update_self, hk3]⟩

theorem setupCode_spec (inst : CostFlowInstance) {w : ℕ} (hw : Fits w inst.wordBound) :
    ∃ y, ExecWithin w setupCode (Data.init inst.encode) y 17 ∧ CtxInv inst y := by
  have h1 : 2 + inst.n * inst.n = inCostAddr inst.n := rfl
  have h2 : inCostAddr inst.n + inst.n * inst.n = inBalAddr inst.n := by
    change 2 + inst.n * inst.n + inst.n * inst.n = 2 + 2 * inst.n * inst.n
    rw [Nat.add_assoc, ← Nat.two_mul, Nat.mul_assoc]
  have h3 : inBalAddr inst.n + inst.n = capAddr inst.n := rfl
  have h4 : capAddr inst.n + (inst.n + 1) * (inst.n + 1) = scCostAddr inst.n := rfl
  have h5 : scCostAddr inst.n + (inst.n + 1) * (inst.n + 1) = flowAddr inst.n := rfl
  have h6 : flowAddr inst.n + (inst.n + 1) * (inst.n + 1) = exAddr inst.n := rfl
  have h7 : exAddr inst.n + (inst.n + 1) = piAddr inst.n := rfl
  have h8 : piAddr inst.n + (inst.n + 1) = curAddr inst.n := rfl
  have h9 : curAddr inst.n + (inst.n + 1) = ordAddr inst.n := rfl
  have h10 : ordAddr inst.n + (inst.n + 1) = outAddr inst.n := rfl
  have hf_out : Fits w (outAddr inst.n) := fits_le_out_end hw (Nat.le_add_right _ _)
  have hf_ord : Fits w (ordAddr inst.n) := hf_out.of_le (Nat.le_add_right _ _)
  have hf_cur : Fits w (curAddr inst.n) := hf_ord.of_le (Nat.le_add_right _ _)
  have hf_pi : Fits w (piAddr inst.n) := hf_cur.of_le (Nat.le_add_right _ _)
  have hf_ex : Fits w (exAddr inst.n) := hf_pi.of_le (Nat.le_add_right _ _)
  have hf_fl : Fits w (flowAddr inst.n) := hf_ex.of_le (Nat.le_add_right _ _)
  have hf_sc : Fits w (scCostAddr inst.n) := hf_fl.of_le (Nat.le_add_right _ _)
  have hf_cap : Fits w (capAddr inst.n) := hf_sc.of_le (Nat.le_add_right _ _)
  have hf_ib : Fits w (inBalAddr inst.n) := hf_cap.of_le (Nat.le_add_right _ _)
  have hf_ic : Fits w (inCostAddr inst.n) := hf_ib.of_le (h2 ▸ Nat.le_add_right _ _)
  wram_exec (disch := first | assumption | exact Nat.le_refl _)
    [setupCode, init_mem_n inst, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      fits_addr hw ((Nat.le_of_ble_eq_true rfl : 1 ≤ 32).trans (Nat.le_add_left 32 _)),
      fits_addr hw ((Nat.le_of_ble_eq_true rfl : 2 ≤ 32).trans (Nat.le_add_left 32 _)),
      fits_addr_of_le_sq hw (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)),
      fits_addr_of_le_sq hw (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),
      fits_addr_of_le_sq hw le_rfl, hf_ic, hf_ib,
      hf_cap, hf_sc, hf_fl, hf_ex, hf_pi, hf_cur, hf_ord, hf_out]
  exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, fun _ _ => rfl⟩

theorem zeroNOutCode_spec (inst : CostFlowInstance) {w : ℕ} (hw : Fits w inst.wordBound)
    {x : Data 38} (hx : CtxInv inst x) :
    ∃ y, ExecWithin w zeroNOutCode x y 3 ∧ CtxInv inst y ∧
      outputList y.mem (y.regs outBase) = [1] := by
  wram_exec (disch := first | assumption | exact Nat.le_refl _)
    [zeroNOutCode, hx.houtBase, hx.hcOne,
      fits_outAddr_add hw ((Nat.le_of_ble_eq_true rfl : 1 ≤ 4).trans (Nat.le_add_left 4 _))]
  have hle0 : capAddr inst.n ≤ outAddr inst.n := capAddr_le_outAddr inst.n
  have hy_ctx := ((hx.write_ge hle0 1).set (r := rAddr) (Or.inr (Nat.le_of_ble_eq_true rfl))
    (outAddr inst.n + 1)).write_ge (hle0.trans (Nat.le_succ _)) 1
  refine ⟨hy_ctx, ?_⟩
  rw [hy_ctx.houtBase, outputList_eq_iff]
  exact ⟨by
    rw [Data.write_mem_of_ne (Nat.ne_of_lt (Nat.lt_succ_self _)), Data.set_mem, Data.write_mem_self]
    rfl, fun ⟨i, hi⟩ => by
    cases i with
    | zero => exact Data.write_mem_self _ _ _
    | succ k => exact absurd hi (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le k)))⟩

theorem infeasOutCode_spec (inst : CostFlowInstance) {w : ℕ} {x : Data 38}
    (hx : CtxInv inst x) :
    ∃ y, ExecWithin w infeasOutCode x y 1 ∧ CtxInv inst y ∧
      outputList y.mem (y.regs outBase) = [] := by
  wram_exec (disch := first | assumption | exact Nat.le_refl _)
    [infeasOutCode, hx.houtBase, hx.hcZero]
  have hy_ctx : CtxInv inst (x.write (outAddr inst.n) 0) :=
    hx.write_ge (capAddr_le_outAddr inst.n) 0
  refine ⟨hy_ctx, ?_⟩
  rw [hy_ctx.houtBase, outputList_eq_iff]
  exact ⟨Data.write_mem_self _ _ _, fun i => Fin.elim0 i⟩

end Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal
