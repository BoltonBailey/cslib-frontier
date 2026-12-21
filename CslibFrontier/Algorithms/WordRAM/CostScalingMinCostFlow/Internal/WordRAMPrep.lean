/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.WordRAMLayout
public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.Scaling
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.Finset.OrderedFilter
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Word-RAM balance check and Phase-I/II workspace preparation

Proves execution specifications for the front-end Word-RAM preparation subroutines:
* `balCheckCode_spec`: verifies `balanceCheck inst` in `O(n²)` instructions via parameterized
  `capSumLoop_spec` and `balCheckFin_spec`.
* `phase1PrepCode_spec` and `phase1SatCheckCode_spec`: initialize the `(n + 1) × (n + 1)` Phase-I
  auxiliary network in workspace memory (using `exec_loop_2d` and `phase1ArtBody_spec`) and verify
  `Phase1Saturated` via parameterized `checkArcSatCode_spec`.
* `phase2PrepCode_spec`: compacts a Phase-I feasible flow into the `n × n` Phase-II workspace and
  writes `(n + 1)`-scaled integer costs via `exec_loop_2d`.
-/

public section

namespace Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.CostNetwork
open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow
open Cslib.WordRAM
open Cslib.WordRAM.Signed

private theorem rowMajor_ne_of_ne {N ku kv : ℕ} (hku : ku < N) (hkv : kv < N)
    {u v : Fin N} (hne : ¬ (u.val = ku ∧ v.val = kv)) :
    u.val * N + v.val ≠ ku * N + kv := fun h => hne (by
  have h1 : u = ⟨ku, hku⟩ ∧ v = ⟨kv, hkv⟩ := List.fin_mul_add_inj.mp h
  exact ⟨congrArg Fin.val h1.1, congrArg Fin.val h1.2⟩)

private theorem fin_filter_insert_sum_le {m : ℕ} (f : Fin m → ℕ) (B : ℕ)
    (hf : ∀ z, f z ≤ B) {k : ℕ} (hlt : k < m) :
    (∑ z ∈ Finset.univ.filter (fun z : Fin m => z.val < k), f z) + f ⟨k, hlt⟩ ≤ m * B := by
  have hu : (⟨k, hlt⟩ : Fin m) ∉ Finset.univ.filter (fun z : Fin m => z.val < k) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_irrefl, not_false_eq_true]
  rw [Nat.add_comm, ← Finset.sum_insert hu]
  calc (∑ z ∈ insert ⟨k, hlt⟩ (Finset.univ.filter (fun z : Fin m => z.val < k)), f z)
      ≤ ∑ z : Fin m, f z := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ ∑ _ : Fin m, B := Finset.sum_le_sum fun z _ => hf z
    _ = m * B := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private theorem forall_fin_lt_succ_iff {n k : ℕ} (hlt : k < n) {P : Fin n → Prop}
    (hP : P ⟨k, hlt⟩) :
    (∀ z : Fin n, z.val < k → P z) ↔ (∀ z : Fin n, z.val < k + 1 → P z) :=
  ⟨fun h z hz => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hz)).elim (h z)
      (fun hze => (Fin.ext hze : z = ⟨k, hlt⟩) ▸ hP),
    fun h z hz => h z (Nat.lt_succ_of_lt hz)⟩

private theorem fits_of_le_sq_maxCap {inst : CostFlowInstance} {w k : ℕ}
    (hw : Fits w inst.wordBound) (hk : k ≤ (inst.n + 1) * (inst.n + 1) * inst.maxCap) :
    Fits w k := by
  have h1 : (inst.n + 1) * (inst.n + 1) ≤ 4 * (inst.n + 1) ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos 3)
  exact fits_val_of_ex_bound hw
    ((hk.trans (Nat.mul_le_mul_right inst.maxCap h1)).trans (Nat.le_add_right _ 2))

private theorem fits_input_cap_read (inst : CostFlowInstance) {w : ℕ}
    (hw : Fits w inst.wordBound) (a b : Fin inst.n) :
    Fits w (a.val * inst.n) ∧ Fits w (a.val * inst.n + b.val) ∧
      Fits w (2 + (a.val * inst.n + b.val)) := by
  have hlt := (List.mul_add_lt_sq a.isLt b.isLt).trans_le
    (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
  have h2_le : 2 + (a.val * inst.n + b.val) ≤ capAddr inst.n + 0 := by
    change 2 + (a.val * inst.n + b.val) ≤ 2 + 2 * inst.n * inst.n + inst.n + 0
    rw [Nat.add_zero, Nat.mul_assoc 2, Nat.two_mul]
    exact (Nat.add_le_add_left ((List.mul_add_lt_sq a.isLt b.isLt).le.trans
      (Nat.le_add_right _ _)) 2).trans (Nat.le_add_right _ _)
  exact ⟨fits_addr_of_le_sq hw ((Nat.le_add_right _ _).trans hlt.le),
    fits_addr_of_le_sq hw hlt.le, (fits_capAddr_add hw (Nat.zero_le _)).of_le h2_le⟩

private theorem fits_balance_parts (inst : CostFlowInstance) {w : ℕ}
    (hw : Fits w inst.wordBound) (hin : InputFits w inst.encode) (u : Fin inst.n) :
    Fits w (inBalAddr inst.n + u.val) ∧ Fits w (inst.balance u).natAbs ∧
      Fits w (if inst.balance u < 0 then 1 else 0) := by
  have hbal_fit : Fits w (Signed.encode (inst.balance u)) :=
    hin.2 _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨u, List.mem_finRange u, rfl⟩)))
  have hmag : Fits w (inst.balance u).natAbs :=
    Signed.encode_div_two (inst.balance u) ▸ hbal_fit.of_le (Nat.div_le_self _ 2)
  have hle : inBalAddr inst.n + u.val ≤ capAddr inst.n + 0 :=
    (Nat.add_le_add_left u.isLt.le (inBalAddr inst.n)).trans (Nat.le_add_right _ 0)
  exact ⟨(fits_capAddr_add hw (Nat.zero_le _)).of_le hle, hmag, (by
    split_ifs <;> exact fits_addr hw
      (Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_left 32 _)))⟩

private theorem fits_lt_2n_of_lt_n {inst : CostFlowInstance} {w k : ℕ}
    (hw : Fits w inst.wordBound) (hk : k < inst.n) : Fits w (k + 1) :=
  fits_of_le_succ_n hw ((Nat.succ_le_of_lt hk).trans (Nat.le_succ _))

/-! ### Balance check (`balCheckCode`) -/

section BalanceCheck

variable (inst : CostFlowInstance) {w : ℕ}

private theorem capSumLoop_spec (hw : Fits w inst.wordBound) (u : Fin inst.n) (isRow : Bool)
    {x : Data 38} (hx : CtxInv inst x)
    (hu : x.regs rU = u.val) (hpos : x.regs rPos = 0) (hv : x.regs rV = 0) :
    ∃ y, ExecWithin w (Code.loop (.lt rV rNOrig)
        (if isRow then capSumBody rU rV else capSumBody rV rU)) x y (8 * inst.n + 2) ∧
      CtxInv inst y ∧ y.mem = x.mem ∧ RegFrame [rAddr, rAddr2, rPos, rV] x y ∧
      y.regs rPos = ∑ v : Fin inst.n, if isRow then inst.cap u v else inst.cap v u := by
  let entry : Fin inst.n → ℕ := fun v => if isRow then inst.cap u v else inst.cap v u
  have hcap_le (v : Fin inst.n) : entry v ≤ inst.maxCap := by
    dsimp only [entry]
    split_ifs <;> exact inst.cap_le_maxCap _ _
  let P (j : ℕ) (t : Data 38) : Prop :=
    CtxInv inst t ∧ t.mem = x.mem ∧ RegFrame [rAddr, rAddr2, rPos, rV] x t ∧
    t.regs rPos = ∑ v ∈ Finset.univ.filter (fun v : Fin inst.n => v.val < j), entry v
  obtain ⟨y, hy_ex, hy_c, hy_mem, hy_fr, hy_pos⟩ :=
    exec_loop_count_zero w (if isRow then capSumBody rU rV else capSumBody rV rU) rV 6 P
      (fun _ _ h => h.1.hrNOrig)
      (fun j t hjlt hj ⟨htc, htmem, htfr, htpos⟩ => by
        let v : Fin inst.n := ⟨j, hjlt⟩
        have htu : t.regs rU = u.val := (htfr.apply rU (notMem rfl)).trans hu
        have hf_pos : Fits w (t.regs rPos + entry v) := fits_of_le_sq_maxCap hw
          ((htpos ▸ fin_filter_insert_sum_le entry inst.maxCap hcap_le hjlt).trans
            (Nat.mul_le_mul_right _
              ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))))
        have hstep :
            ∃ t', ExecWithin w (if isRow then capSumBody rU rV else capSumBody rV rU) t t' 6 ∧
            CtxInv inst t' ∧ t'.mem = t.mem ∧ RegFrame [rAddr, rAddr2, rPos, rV] t t' ∧
            t'.regs rPos = t.regs rPos + entry v ∧ t'.regs rV = j + 1 := by
          cases isRow
          · simp only [entry, Bool.false_eq_true, ↓reduceIte] at hf_pos ⊢
            obtain ⟨hf1, hf2, hf3⟩ := fits_input_cap_read inst hw v u
            have hmem : t.mem (2 + (j * inst.n + u.val)) = inst.cap v u := htc.mem_cap v u
            wram_exec (disch := first | assumption | exact Nat.le_refl _)
              [capSumBody, hj, htc.hrNOrig, htu, htc.hcTwo, hmem, htc.hcOne,
                hf1, hf2, hf3, hf_pos, fits_lt_2n_of_lt_n hw hjlt]
            exact ⟨by ctxPreserve, rfl, by regFrame, by wram_simp, by wram_simp⟩
          · simp only [entry, ↓reduceIte] at hf_pos ⊢
            obtain ⟨hf1, hf2, hf3⟩ := fits_input_cap_read inst hw u v
            have hmem : t.mem (2 + (u.val * inst.n + j)) = inst.cap u v := htc.mem_cap u v
            wram_exec (disch := first | assumption | exact Nat.le_refl _)
              [capSumBody, hj, htc.hrNOrig, htu, htc.hcTwo, hmem, htc.hcOne,
                hf1, hf2, hf3, hf_pos, fits_lt_2n_of_lt_n hw hjlt]
            exact ⟨by ctxPreserve, rfl, by regFrame, by wram_simp, by wram_simp⟩
        obtain ⟨t', ht'ex, ht'c, ht'm, ht'fr, ht'pos, ht'v⟩ := hstep
        refine ⟨t', ht'ex, ⟨ht'c, ht'm.trans htmem, htfr.trans ht'fr, ?_⟩, ht'v⟩
        rw [ht'pos, Finset.filter_fin_lt_succ hjlt,
          Finset.sum_insert (by simp), htpos, Nat.add_comm])
      hv ⟨hx, rfl, RegFrame.refl x, by simp [hpos]⟩
  exact ⟨y, hy_ex.mono (Nat.mul_comm inst.n 8 ▸ Nat.le_refl _), hy_c, hy_mem, hy_fr,
    hy_pos.trans (congrArg (·.sum entry) (Finset.filter_true_of_mem fun v _ => v.isLt))⟩

private abbrev balOkVertex (u : Fin inst.n) : Prop :=
  (0 ≤ inst.balance u → inst.balance u ≤ ∑ v : Fin inst.n, (inst.cap u v : ℤ)) ∧
  (inst.balance u < 0 → -inst.balance u ≤ ∑ v : Fin inst.n, (inst.cap v u : ℤ))

private def posBalPart (u : Fin inst.n) : ℕ :=
  if 0 ≤ inst.balance u ∧ inst.balance u ≤ ∑ v : Fin inst.n, (inst.cap u v : ℤ)
  then (inst.balance u).natAbs else 0

private def negBalPart (u : Fin inst.n) : ℕ :=
  if inst.balance u < 0 ∧ -inst.balance u ≤ ∑ v : Fin inst.n, (inst.cap v u : ℤ)
  then (inst.balance u).natAbs else 0

private theorem posBalPart_le (z : Fin inst.n) : posBalPart inst z ≤ inst.n * inst.maxCap := by
  unfold posBalPart
  split_ifs with h
  · exact Nat.cast_le (α := ℤ).mp ((Int.natAbs_of_nonneg h.1 ▸ h.2).trans
      (sum_fin_natCast_le_mul (inst.cap z) inst.maxCap (inst.cap_le_maxCap z)))
  · exact Nat.zero_le _

private theorem negBalPart_le (z : Fin inst.n) : negBalPart inst z ≤ inst.n * inst.maxCap := by
  unfold negBalPart
  split_ifs with h
  · exact Nat.cast_le (α := ℤ).mp ((Int.ofNat_natAbs_of_nonpos h.1.le ▸ h.2).trans
      (sum_fin_natCast_le_mul (fun v => inst.cap v z) inst.maxCap fun v => inst.cap_le_maxCap v z))
  · exact Nat.zero_le _

private theorem balCheckBranch_tail_spec (hw : Fits w inst.wordBound) {k : ℕ} (hlt : k < inst.n)
    {capCode : Code .standard 38} {s₁ : Data 38} {rAcc rOth : Fin 38} {capSum : ℕ}
    {accPart othPart : Fin inst.n → ℕ}
    (hloop : ∃ t₁, ExecWithin w capCode s₁ t₁ (8 * inst.n + 2) ∧ CtxInv inst t₁ ∧
      t₁.mem = s₁.mem ∧ RegFrame [rAddr, rAddr2, rPos, rV] s₁ t₁ ∧ t₁.regs rPos = capSum)
    (hs₁_u : s₁.regs rU = k)
    (hs₁_rel : s₁.regs rRel = if ∀ z : Fin inst.n, z.val < k → balOkVertex inst z then 1 else 0)
    (hs₁_acc : s₁.regs rAcc =
      ∑ z ∈ Finset.univ.filter (fun z : Fin inst.n => z.val < k), accPart z)
    (hs₁_oth : s₁.regs rOth =
      ∑ z ∈ Finset.univ.filter (fun z : Fin inst.n => z.val < k), othPart z)
    (hs₁_exr : s₁.regs rEx = (inst.balance ⟨k, hlt⟩).natAbs)
    (hsum_le : s₁.regs rAcc + accPart ⟨k, hlt⟩ ≤ inst.n * inst.n * inst.maxCap)
    (hoth_zero : othPart ⟨k, hlt⟩ = 0)
    (hok_iff : balOkVertex inst ⟨k, hlt⟩ ↔ (inst.balance ⟨k, hlt⟩).natAbs ≤ capSum)
    (hacc_eq : accPart ⟨k, hlt⟩ =
      if (inst.balance ⟨k, hlt⟩).natAbs ≤ capSum then (inst.balance ⟨k, hlt⟩).natAbs else 0)
    (hrAcc_fr : List.elem rAcc [rAddr, rAddr2, rPos, rV] = false)
    (hrOth_fr : List.elem rOth [rAddr, rAddr2, rPos, rV] = false)
    (hne_acc : Nat.beq rAcc.val rOth.val = false)
    (hrAcc_hi : Nat.ble 23 rAcc.val = true)
    (hrAcc_u : Nat.beq rU.val rAcc.val = false)
    (hrAcc_rel : Nat.beq rRel.val rAcc.val = false)
    (hrOth_rel : Nat.beq rRel.val rOth.val = false) :
    ∃ s₂, ExecWithin (B := .standard) w
        (Code.seq capCode
          (Code.branch (.lt rPos rEx) (ram[ rRel ← cZero ]) (ram[ rAcc ← rAcc + rEx ])))
        s₁ s₂ (8 * inst.n + 5) ∧
      CtxInv inst s₂ ∧ s₂.mem = s₁.mem ∧ s₂.regs rU = k ∧
      s₂.regs rRel = (if ∀ z : Fin inst.n, z.val < k + 1 → balOkVertex inst z then 1 else 0) ∧
      s₂.regs rAcc =
        ∑ z ∈ Finset.univ.filter (fun z : Fin inst.n => z.val < k + 1), accPart z ∧
      s₂.regs rOth =
        ∑ z ∈ Finset.univ.filter (fun z : Fin inst.n => z.val < k + 1), othPart z := by
  obtain ⟨t₁, ht₁_ex, ht₁_c, ht₁_mem, ht₁_fr, ht₁_pos⟩ := hloop
  have ht₁_u : t₁.regs rU = k := (ht₁_fr.apply rU (notMem rfl)).trans hs₁_u
  have ht₁_exr := (ht₁_fr.apply rEx (notMem rfl)).trans hs₁_exr
  have hne_rel_acc : rRel ≠ rAcc := Fin.ne_of_val_ne (Nat.ne_of_beq_eq_false hrAcc_rel)
  let u : Fin inst.n := ⟨k, hlt⟩
  have hfilt_succ := Finset.filter_fin_lt_succ hlt
  have hu_not : u ∉ Finset.univ.filter (fun z : Fin inst.n => z.val < k) := by simp [u]
  by_cases hlt_cap : capSum < (inst.balance u).natAbs
  · have hbr_t := ExecWithin.branch_pos (cond := .lt rPos rEx) (neg := ram[ rAcc ← rAcc + rEx ])
      (by simpa only [Cond.holds_lt, ht₁_pos, ht₁_exr] using hlt_cap) (exec_zero_reg w ht₁_c rRel)
    have hnot_le : ¬ (inst.balance u).natAbs ≤ capSum := not_le.mpr hlt_cap
    exact ⟨t₁.set rRel 0, (ht₁_ex.seq hbr_t).mono (Nat.add_le_add_left (Nat.le_succ _) _),
      by ctxPreserve, ht₁_mem, by wram_simp [ht₁_u],
      by rw [Data.set_regs_self,
           ite_eq_right (fun hall => hnot_le (hok_iff.mp (hall u (Nat.lt_succ_self k))))],
      by rw [Data.set_regs_of_ne hne_rel_acc.symm, ht₁_fr.apply rAcc (notMem hrAcc_fr), hs₁_acc,
           hfilt_succ, Finset.sum_insert hu_not, hacc_eq, ite_eq_right hnot_le, zero_add],
      by rw [Data.set_regs_of_ne (Fin.ne_of_val_ne (Nat.ne_of_beq_eq_false hrOth_rel)).symm,
           ht₁_fr.apply rOth (notMem hrOth_fr), hs₁_oth, hfilt_succ, Finset.sum_insert hu_not,
           hoth_zero, zero_add]⟩
  · have hle_cap : (inst.balance u).natAbs ≤ capSum := not_lt.mp hlt_cap
    have hacc_u : accPart u = (inst.balance u).natAbs := by rw [hacc_eq, ite_eq_left hle_cap]
    have ht₁_acc := ht₁_fr.apply rAcc (notMem hrAcc_fr)
    have hadd_ex : ExecWithin (B := .standard) w (ram[ rAcc ← rAcc + rEx ]) t₁
        (t₁.set rAcc (s₁.regs rAcc + (inst.balance u).natAbs)) 1 := by
      simpa only [BinOp.eval, ht₁_acc, ht₁_exr] using ExecWithin.bin (w := w) (x := t₁) (f := .add)
        (d := rAcc) (i := rAcc) (j := rEx) (by
          simpa only [BinOp.eval, ht₁_acc, ht₁_exr] using fits_of_le_sq_maxCap hw
            ((hacc_u ▸ hsum_le).trans (Nat.mul_le_mul_right _
              (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)))))
    exact ⟨t₁.set rAcc (s₁.regs rAcc + (inst.balance u).natAbs),
      (ht₁_ex.seq (ExecWithin.branch_neg
        (by simpa only [Cond.holds_lt, ht₁_pos, ht₁_exr] using hlt_cap) hadd_ex)).mono
        (by rw [Nat.add_assoc]),
      ht₁_c.set (Or.inr (Nat.le_of_ble_eq_true hrAcc_hi)) _, ht₁_mem,
      by rw [Data.set_regs_of_ne (Fin.ne_of_val_ne (Nat.ne_of_beq_eq_false hrAcc_u)), ht₁_u],
      by rw [Data.set_regs_of_ne hne_rel_acc, (ht₁_fr.apply rRel (notMem rfl)).trans hs₁_rel]
         simp only [forall_fin_lt_succ_iff hlt (hok_iff.mpr hle_cap)],
      by rw [Data.set_regs_self, hs₁_acc, hfilt_succ, Finset.sum_insert hu_not, hacc_u,
           Nat.add_comm],
      by rw [Data.set_regs_of_ne (Fin.ne_of_val_ne (Nat.ne_of_beq_eq_false hne_acc)).symm,
           ht₁_fr.apply rOth (notMem hrOth_fr), hs₁_oth, hfilt_succ, Finset.sum_insert hu_not,
           hoth_zero, zero_add]⟩

private theorem balCheckBranch_arm_spec (hw : Fits w inst.wordBound) {k : ℕ} (hlt : k < inst.n)
    {s₁ : Data 38} (hs₁_ctx : CtxInv inst s₁) (hs₁_u : s₁.regs rU = k)
    (hs₁_rel : s₁.regs rRel = if ∀ z : Fin inst.n, z.val < k → balOkVertex inst z then 1 else 0)
    (hs₁_del : s₁.regs rDelta =
      ∑ z ∈ Finset.univ.filter (fun z : Fin inst.n => z.val < k), posBalPart inst z)
    (hs₁_rc : s₁.regs rRc =
      ∑ z ∈ Finset.univ.filter (fun z : Fin inst.n => z.val < k), negBalPart inst z)
    (hs₁_exr : s₁.regs rEx = (inst.balance ⟨k, hlt⟩).natAbs)
    (hs₁_cur : s₁.regs rCur = if inst.balance ⟨k, hlt⟩ < 0 then 1 else 0)
    (hs₁_pos : s₁.regs rPos = 0) (hs₁_v : s₁.regs rV = 0)
    (hsum_pos_le : s₁.regs rDelta + posBalPart inst ⟨k, hlt⟩ ≤ inst.n * inst.n * inst.maxCap)
    (hsum_neg_le : s₁.regs rRc + negBalPart inst ⟨k, hlt⟩ ≤ inst.n * inst.n * inst.maxCap) :
    ∃ s₂, ExecWithin w balCheckBranch s₁ s₂ (10 * inst.n + 10) ∧
      CtxInv inst s₂ ∧ s₂.mem = s₁.mem ∧ s₂.regs rU = k ∧
      s₂.regs rRel = (if ∀ z : Fin inst.n, z.val < k + 1 → balOkVertex inst z then 1 else 0) ∧
      s₂.regs rDelta =
        ∑ z ∈ Finset.univ.filter (fun z : Fin inst.n => z.val < k + 1), posBalPart inst z ∧
      s₂.regs rRc =
        ∑ z ∈ Finset.univ.filter (fun z : Fin inst.n => z.val < k + 1), negBalPart inst z := by
  have hbud2 : 8 * inst.n + 5 + 2 ≤ 10 * inst.n + 10 :=
    (Nat.add_assoc (8 * inst.n) 5 2).symm ▸ Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.le_of_ble_eq_true rfl)) (Nat.le_of_ble_eq_true rfl)
  by_cases hneg : inst.balance ⟨k, hlt⟩ < 0
  · have hcap : -inst.balance ⟨k, hlt⟩ ≤ ∑ w : Fin inst.n, (inst.cap w ⟨k, hlt⟩ : ℤ) ↔
        (inst.balance ⟨k, hlt⟩).natAbs ≤ ∑ w : Fin inst.n, inst.cap w ⟨k, hlt⟩ := by
      rw [← Int.ofNat_natAbs_of_nonpos hneg.le, ← Nat.cast_sum, Int.ofNat_le]
    obtain ⟨s₂, h1, h2, h3, h4, h5, h6, h7⟩ := balCheckBranch_tail_spec inst hw hlt
      (by simpa only [Bool.false_eq_true, ↓reduceIte] using
            capSumLoop_spec inst hw ⟨k, hlt⟩ false hs₁_ctx hs₁_u hs₁_pos hs₁_v)
      hs₁_u hs₁_rel hs₁_rc hs₁_del hs₁_exr hsum_neg_le
      (ite_eq_right fun h => absurd h.1 (not_le_of_gt hneg))
      ⟨fun h => hcap.mp (h.2 hneg), fun h => ⟨fun h0 => absurd h0 (not_le_of_gt hneg),
        fun _ => hcap.mpr h⟩⟩
      (by simp only [negBalPart, hneg, true_and, hcap]) rfl rfl rfl rfl rfl rfl rfl
    exact ⟨s₂, (ExecWithin.branch_neg
      (by simp [Cond.holds_eq, hs₁_cur, hneg, hs₁_ctx.hcZero]) h1).mono hbud2,
      h2, h3, h4, h5, h7, h6⟩
  · have hnonneg : 0 ≤ inst.balance ⟨k, hlt⟩ := not_lt.mp hneg
    have hcap : inst.balance ⟨k, hlt⟩ ≤ ∑ w : Fin inst.n, (inst.cap ⟨k, hlt⟩ w : ℤ) ↔
        (inst.balance ⟨k, hlt⟩).natAbs ≤ ∑ w : Fin inst.n, inst.cap ⟨k, hlt⟩ w := by
      rw [← Int.natAbs_of_nonneg hnonneg, ← Nat.cast_sum]
      exact Nat.cast_le
    obtain ⟨s₂, h1, h2, h3, h4, h5, h6, h7⟩ := balCheckBranch_tail_spec inst hw hlt
      (by simpa only [↓reduceIte] using
            capSumLoop_spec inst hw ⟨k, hlt⟩ true hs₁_ctx hs₁_u hs₁_pos hs₁_v)
      hs₁_u hs₁_rel hs₁_del hs₁_rc hs₁_exr hsum_pos_le
      (ite_eq_right fun h => hneg h.1)
      ⟨fun h => hcap.mp (h.1 hnonneg), fun h => ⟨fun _ => hcap.mpr h, fun h0 => absurd h0 hneg⟩⟩
      (by simp only [posBalPart, hnonneg, true_and, hcap]) rfl rfl rfl rfl rfl rfl rfl
    exact ⟨s₂, (ExecWithin.branch_pos
      (by simp [Cond.holds_eq, hs₁_cur, hneg, hs₁_ctx.hcZero]) h1).mono
      ((Nat.add_le_add_left (Nat.le_succ 1) _).trans hbud2),
      h2, h3, h4, h5, h6, h7⟩

private theorem balCheckBody_spec (hw : Fits w inst.wordBound) (hin : InputFits w inst.encode)
    {s : Data 38} (hsc : CtxInv inst s) {k : ℕ} (hk : s.regs rU = k) (hlt : k < inst.n)
    (hsrel : s.regs rRel = if ∀ u : Fin inst.n, u.val < k → balOkVertex inst u then 1 else 0)
    (hsdel : s.regs rDelta =
      ∑ u ∈ Finset.univ.filter (fun u : Fin inst.n => u.val < k), posBalPart inst u)
    (hsrc : s.regs rRc =
      ∑ u ∈ Finset.univ.filter (fun u : Fin inst.n => u.val < k), negBalPart inst u) :
    ∃ s', ExecWithin w balCheckBody s s' (10 * inst.n + 20) ∧
      CtxInv inst s' ∧ s'.mem = s.mem ∧ s'.regs rU = k + 1 ∧
      s'.regs rRel = (if ∀ u : Fin inst.n, u.val < k + 1 → balOkVertex inst u then 1 else 0) ∧
      s'.regs rDelta =
        ∑ u ∈ Finset.univ.filter (fun u : Fin inst.n => u.val < k + 1), posBalPart inst u ∧
      s'.regs rRc =
        ∑ u ∈ Finset.univ.filter (fun u : Fin inst.n => u.val < k + 1), negBalPart inst u := by
  let u : Fin inst.n := ⟨k, hlt⟩
  obtain ⟨hf_ibk, hf_mag, hf_sgn⟩ := fits_balance_parts inst hw hin u
  have hmem_u : s.mem (inBalAddr inst.n + k) = Signed.encode (inst.balance u) := hsc.mem_bal u
  have hf_ibk' : Fits w (inBalAddr inst.n + k) := hf_ibk
  have hpre : ∃ s₁, ExecWithin w balCheckPre s s₁ 6 ∧
      CtxInv inst s₁ ∧ s₁.mem = s.mem ∧ s₁.regs rU = k ∧
      s₁.regs rRel = s.regs rRel ∧ s₁.regs rDelta = s.regs rDelta ∧ s₁.regs rRc = s.regs rRc ∧
      s₁.regs rEx = (inst.balance u).natAbs ∧
      s₁.regs rCur = (if inst.balance u < 0 then 1 else 0) ∧
      s₁.regs rPos = 0 ∧ s₁.regs rV = 0 := by
    wram_exec (disch := first | assumption | exact Nat.le_refl _)
      [balCheckPre, hk, hsc.hrInBal, hmem_u, hsc.hcTwo,
      hsc.hcZero, Signed.encode_div_two, Signed.encode_mod_two, hf_ibk', hf_mag, hf_sgn]
    exact ⟨by ctxPreserve, rfl, by wram_simp [hk], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  obtain ⟨s₁, hs₁_ex, hs₁_ctx, hs₁_mem, hs₁_u, hs₁_rel, hs₁_del, hs₁_rc, hs₁_exr, hs₁_cur,
    hs₁_pos, hs₁_v⟩ := hpre
  obtain ⟨s₂, hs₂_ex, hs₂_c, hs₂_mem, hs₂_u, hs₂_rel, hs₂_del, hs₂_rc⟩ :=
    balCheckBranch_arm_spec inst hw hlt hs₁_ctx hs₁_u (hs₁_rel.trans hsrel)
      (hs₁_del.trans hsdel) (hs₁_rc.trans hsrc) hs₁_exr hs₁_cur hs₁_pos hs₁_v
      (by rw [hs₁_del, hsdel, Nat.mul_assoc]
          exact fin_filter_insert_sum_le (posBalPart inst) _ (posBalPart_le inst) hlt)
      (by rw [hs₁_rc, hsrc, Nat.mul_assoc]
          exact fin_filter_insert_sum_le (negBalPart inst) _ (negBalPart_le inst) hlt)
  exact ⟨s₂.set rU (k + 1), (hs₁_ex.seq (hs₂_ex.seq
      (exec_inc_reg hs₂_c rU hs₂_u (fits_lt_2n_of_lt_n hw hlt)))).mono
    (by rw [Nat.add_comm 6, Nat.add_assoc, Nat.add_assoc]
        exact Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) _),
    by ctxPreserve, hs₂_mem.trans hs₁_mem, by wram_simp, by wram_simp [hs₂_rel],
    by wram_simp [hs₂_del], by wram_simp [hs₂_rc]⟩

private theorem sum_posBalPart_eq_negBalPart_iff (hall : ∀ u : Fin inst.n, balOkVertex inst u) :
    (∑ u : Fin inst.n, posBalPart inst u) = (∑ u : Fin inst.n, negBalPart inst u) ↔
      (∑ u : Fin inst.n, inst.balance u) = 0 := by
  have hdiff : ((∑ u : Fin inst.n, posBalPart inst u : ℕ) : ℤ) -
      ((∑ u : Fin inst.n, negBalPart inst u : ℕ) : ℤ) = ∑ u : Fin inst.n, inst.balance u := by
    rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    obtain ⟨h1, h2⟩ := hall u
    unfold posBalPart negBalPart
    split_ifs <;> omega
  refine ⟨fun heq => ?_, fun h0 => Nat.cast_injective (R := ℤ) (sub_eq_zero.mp (hdiff.trans h0))⟩
  rw [heq, sub_self] at hdiff
  exact hdiff.symm

private theorem balCheckFin_spec {x₂ : Data 38} (hx₂_c : CtxInv inst x₂)
    (hx₂_rel : x₂.regs rRel = if ∀ u : Fin inst.n, balOkVertex inst u then 1 else 0)
    (hx₂_del : x₂.regs rDelta = ∑ u : Fin inst.n, posBalPart inst u)
    (hx₂_rc : x₂.regs rRc = ∑ u : Fin inst.n, negBalPart inst u) :
    ∃ y, ExecWithin w balCheckFin x₂ y 3 ∧ CtxInv inst y ∧ y.mem = x₂.mem ∧
      y.regs rRel = if balanceCheck inst = true then 1 else 0 := by
  by_cases hdeq : x₂.regs rDelta = x₂.regs rRc
  · refine ⟨x₂.set rRel (x₂.regs rRel),
      (ExecWithin.branch_pos (by simp [Cond.holds_eq, hdeq])
        (ExecWithin.copy (d := rRel) (s := rRel))).mono (Nat.le_of_ble_eq_true rfl),
      by ctxPreserve, rfl, ?_⟩
    rw [Data.set_regs_self, hx₂_rel, balanceCheck]
    by_cases hall : ∀ u : Fin inst.n, balOkVertex inst u
    · rw [ite_eq_left hall, ite_eq_left (decide_eq_true ⟨(sum_posBalPart_eq_negBalPart_iff inst
        hall).mp (hx₂_del.symm.trans (hdeq.trans hx₂_rc)), hall⟩)]
    · rw [ite_eq_right hall, ite_eq_right (by
        rw [decide_eq_false fun h => hall h.2]
        exact Bool.false_ne_true)]
  · exact ⟨x₂.set rRel 0, (ExecWithin.branch_neg (by simp [Cond.holds_eq, hdeq])
        (exec_zero_reg w hx₂_c rRel)).mono (Nat.le_of_ble_eq_true rfl),
      by ctxPreserve, rfl, by
        rw [Data.set_regs_self, balanceCheck, decide_eq_false fun ⟨h0, hall⟩ => hdeq (hx₂_del.trans
          (((sum_posBalPart_eq_negBalPart_iff inst hall).mpr h0).trans hx₂_rc.symm))]
        rfl⟩

theorem balCheckCode_spec (hw : Fits w inst.wordBound) (hin : InputFits w inst.encode)
    {x : Data 38} (hx : CtxInv inst x) :
    ∃ y, ExecWithin w balCheckCode x y (10 * inst.n * inst.n + 24 * inst.n + 12) ∧
      CtxInv inst y ∧ y.mem = x.mem ∧
      y.regs rRel = (if balanceCheck inst = true then 1 else 0) := by
  let P (k : ℕ) (s : Data 38) : Prop :=
    CtxInv inst s ∧ s.mem = x.mem ∧
    s.regs rRel = (if ∀ u : Fin inst.n, u.val < k → balOkVertex inst u then 1 else 0) ∧
    s.regs rDelta =
      ∑ u ∈ Finset.univ.filter (fun u : Fin inst.n => u.val < k), posBalPart inst u ∧
    s.regs rRc = ∑ u ∈ Finset.univ.filter (fun u : Fin inst.n => u.val < k), negBalPart inst u
  have hinit : ∃ x₁, ExecWithin w balCheckInit x x₁ 4 ∧ P 0 x₁ ∧ x₁.regs rU = 0 := by
    wram_exec (disch := first | assumption | exact Nat.le_refl _)
      [balCheckInit, hx.hcOne, hx.hcZero]
    exact ⟨⟨by ctxPreserve, rfl, by simp [Data.set_regs_of_ne, Data.set_regs_self],
      by simp [Data.set_regs_of_ne, Data.set_regs_self],
      by simp [Data.set_regs_of_ne, Data.set_regs_self]⟩, by wram_simp⟩
  obtain ⟨x₁, hx₁_ex, hx₁_B, hx₁_u⟩ := hinit
  obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_mem, hx₂_rel, hx₂_del, hx₂_rc⟩ :=
    exec_loop_count_zero w balCheckBody rU (10 * inst.n + 20) P (fun _ _ h => h.1.hrNOrig)
      (fun k s hlt hk ⟨hsc, hsm, hsrel, hsdel, hsrc⟩ => by
        obtain ⟨s', hs'_ex, hs'_c, hs'_mem, hs'_u, hs'_rel, hs'_del, hs'_rc⟩ :=
          balCheckBody_spec inst hw hin hsc hk hlt hsrel hsdel hsrc
        exact ⟨s', hs'_ex, ⟨hs'_c, hs'_mem.trans hsm, hs'_rel, hs'_del, hs'_rc⟩, hs'_u⟩)
      hx₁_u hx₁_B
  have hfilt_univ := Finset.filter_true_of_mem fun (u : Fin inst.n) (_ : u ∈ Finset.univ) => u.isLt
  obtain ⟨y, hy_ex, hy_ctx, hy_mem, hy_rel⟩ := balCheckFin_spec inst hx₂_c
    (by simpa only [show (∀ u : Fin inst.n, u.val < inst.n → balOkVertex inst u) ↔
        ∀ u : Fin inst.n, balOkVertex inst u from ⟨fun h u => h u u.isLt, fun h u _ => h u⟩]
      using hx₂_rel) (hfilt_univ ▸ hx₂_del) (hfilt_univ ▸ hx₂_rc)
  refine ⟨y, (hx₁_ex.seq (hx₂_ex.seq hy_ex)).mono ?_, hy_ctx, hy_mem.trans hx₂_mem, hy_rel⟩
  rw [Nat.add_assoc (10 * inst.n) 20 2, Nat.mul_add, Nat.mul_left_comm inst.n 10,
    ← Nat.mul_assoc 10]
  omega

end BalanceCheck

/-! ### Phase-I workspace preparation and saturation check -/

section Phase1Prep

variable (inst : CostFlowInstance) {w : ℕ}

private theorem phase1ZeroLoop_spec (hw : Fits w inst.wordBound)
    {x : Data 38} (hx : CtxInv inst x)
    (hrN : x.regs rN = inst.n + 1) (hrTwoN : x.regs rTwoN = 2 * (inst.n + 1))
    (hrRc : x.regs rRc = (inst.n + 1) * (inst.n + 1)) (hrIdx : x.regs rIdx = 0) :
    ∃ y, ExecWithin w (Code.loop (.lt rIdx rRc) phase1ZeroBody) x y
        (9 * (inst.n + 1) * (inst.n + 1) + 2) ∧
      CtxInv inst y ∧ y.regs rN = inst.n + 1 ∧ y.regs rTwoN = 2 * (inst.n + 1) ∧
      (∀ i < (inst.n + 1) * (inst.n + 1),
        y.mem (capAddr inst.n + i) = 0 ∧ y.mem (scCostAddr inst.n + i) = 0 ∧
        y.mem (flowAddr inst.n + i) = 0) := by
  let P (k : ℕ) (s : Data 38) : Prop :=
    CtxInv inst s ∧ s.regs rN = inst.n + 1 ∧ s.regs rTwoN = 2 * (inst.n + 1) ∧
    s.regs rRc = (inst.n + 1) * (inst.n + 1) ∧
    ∀ i < k, s.mem (capAddr inst.n + i) = 0 ∧ s.mem (scCostAddr inst.n + i) = 0 ∧
      s.mem (flowAddr inst.n + i) = 0
  obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, _, hy_z⟩ :=
    exec_loop_count_zero w phase1ZeroBody rIdx 7 P (fun _ _ h => h.2.2.2.1)
      (fun k s hlt hk ⟨hsc, hsn, hs2n, hsrc, hsz⟩ => by
        have hge1 := Nat.le_add_right (capAddr inst.n) k
        have hge2 := capAddr_le_scCostAddr inst.n k
        have hge3 := capAddr_le_flowAddr inst.n k
        wram_exec (disch := first | assumption | exact Nat.le_refl _)
          [phase1ZeroBody, hk, hsc.hbaseCap, hsc.hbaseScCost, hsc.hbaseFlow, hsc.hcZero,
            hsc.hcOne, fits_capAddr_add hw hlt.le, fits_scCostAddr_add hw hlt.le,
            fits_flowAddr_add hw hlt.le, fits_addr_of_le_sq hw (Nat.succ_le_of_lt hlt)]
        refine ⟨⟨by ctxPreserve, by wram_simp [hsn], by wram_simp [hs2n], by wram_simp [hsrc],
          fun i hi => ?_⟩, by wram_simp⟩
        simpa only [Data.set_mem, Data.write_mem] using
          triple_write_step hlt (fun _ _ ha _ => cap_ne_scCost ha)
            (fun _ _ ha _ => cap_ne_flow ha) (fun _ _ ha _ => scCost_ne_flow ha)
            hsz rfl rfl rfl i hi)
      hrIdx ⟨hx, hrN, hrTwoN, hrRc, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  exact ⟨y, hy_ex.mono (by rw [Nat.mul_comm _ (7 + 2), ← Nat.mul_assoc]), hy_c, hy_n, hy_2n, hy_z⟩

private theorem phase1CopyLoop_spec (hw : Fits w inst.wordBound)
    {x : Data 38} (hx : CtxInv inst x) (hrN : x.regs rN = inst.n + 1)
    (hrTwoN : x.regs rTwoN = 2 * (inst.n + 1))
    (hcap0 : ∀ u v : Fin (inst.n + 1),
      x.mem (capAddr inst.n + (u.val * (inst.n + 1) + v.val)) = 0) :
    ∃ y, ExecWithin w (loop2DCode rNOrig phase1CopyRowBody) x y
        (11 * inst.n * inst.n + 6 * inst.n + 3) ∧
      CtxInv inst y ∧ y.regs rN = inst.n + 1 ∧ y.regs rTwoN = 2 * (inst.n + 1) ∧
      (∀ a, scCostAddr inst.n ≤ a → y.mem a = x.mem a) ∧
      ∀ u v : Fin (inst.n + 1),
        y.mem (capAddr inst.n + (u.val * (inst.n + 1) + v.val)) =
          if hu : u.val < inst.n then
            if hv : v.val < inst.n then inst.cap ⟨u.val, hu⟩ ⟨v.val, hv⟩ else 0
          else 0 := by
  let P (ku kv : ℕ) (t : Data 38) : Prop :=
    CtxInv inst t ∧ t.regs rN = inst.n + 1 ∧ t.regs rTwoN = 2 * (inst.n + 1) ∧
    (∀ a, scCostAddr inst.n ≤ a → t.mem a = x.mem a) ∧
    ∀ u v : Fin (inst.n + 1),
      t.mem (capAddr inst.n + (u.val * (inst.n + 1) + v.val)) =
        if hu : (u.val < ku ∨ (u.val = ku ∧ v.val < kv)) ∧ u.val < inst.n then
          if hv : v.val < inst.n then inst.cap ⟨u.val, hu.2⟩ ⟨v.val, hv⟩ else 0
        else 0
  obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_ge, hy_cap⟩ :=
    exec_loop_2d w hw (rLim := rNOrig) (bound := inst.n) (Nat.le_succ _) phase1CopyRowBody 9 P
      (fun _ _ _ h => h.1) (fun _ _ _ h => h.1.hrNOrig)
      (fun s ⟨hc, hn, h2n, hge, hcap⟩ => ⟨hc.set (Or.inr (Nat.le_of_ble_eq_true rfl)) _,
        by wram_simp [hn], by wram_simp [h2n], hge, hcap⟩)
      (fun _ s _ _ ⟨hc, hn, h2n, hge, hcap⟩ => ⟨hc.set (Or.inr (Nat.le_of_ble_eq_true rfl)) _,
        by wram_simp [hn], by wram_simp [h2n], hge, hcap⟩)
      (fun ku kv t hult hvlt htu hkv ⟨htc, htn, ht2n, htge, htcap⟩ => by
        obtain ⟨hf1, hf2, hf3⟩ := fits_input_cap_read inst hw ⟨ku, hult⟩ ⟨kv, hvlt⟩
        have hlt_sq := List.mul_add_lt_sq (Nat.lt_succ_of_lt hult) (Nat.lt_succ_of_lt hvlt)
        have hge_c := Nat.le_add_right (capAddr inst.n) (ku * (inst.n + 1) + kv)
        wram_exec (disch := first | assumption | exact Nat.le_refl _)
          [phase1CopyRowBody, htu, htc.hrNOrig, hkv, htc.hcTwo,
            htc.mem_cap ⟨ku, hult⟩ ⟨kv, hvlt⟩, htn, htc.hbaseCap, htc.hcOne, hf1, hf2, hf3,
            fits_addr_of_le_sq hw ((Nat.le_add_right _ _).trans hlt_sq.le),
            fits_addr_of_le_sq hw hlt_sq.le, fits_capAddr_add hw hlt_sq.le,
            fits_lt_2n_of_lt_n hw hvlt]
        refine ⟨⟨by ctxPreserve, by wram_simp [htn], by wram_simp [ht2n],
          fun a ha => by
            rw [Data.set_mem, Data.write_mem_of_ne (Nat.ne_of_gt
              (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt_sq (capAddr inst.n)) ha))]
            simpa only [Data.set_mem] using htge a ha,
          fun u v => by
            by_cases heq : u.val = ku ∧ v.val = kv
            · rw [Data.set_mem, heq.1, heq.2, Data.write_mem_self]
              simp [hult, hvlt]
            · rw [Data.set_mem, Data.write_mem_of_ne (fun h =>
                rowMajor_ne_of_ne (Nat.lt_succ_of_lt hult) (Nat.lt_succ_of_lt hvlt) heq
                  (Nat.add_left_cancel h)), Data.set_mem, Data.set_mem, Data.set_mem, Data.set_mem,
                Data.set_mem, Data.set_mem, Data.set_mem, htcap u v]
              have hiff : (u.val < ku ∨ u.val = ku ∧ v.val < kv) ↔
                  (u.val < ku ∨ u.val = ku ∧ v.val < kv + 1) :=
                ⟨fun h => h.imp id fun ⟨h1, h2⟩ => ⟨h1, Nat.lt_succ_of_lt h2⟩,
                 fun h => h.imp id fun ⟨h1, h2⟩ => ⟨h1,
                   (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2)).resolve_right fun h3 =>
                     heq ⟨h1, h3⟩⟩⟩
              simp only [hiff]⟩, by wram_simp [htu], by wram_simp⟩)
      (fun ku t hult _ ⟨htc, htn, ht2n, htge, htcap⟩ =>
        ⟨htc.set (Or.inr (Nat.le_of_ble_eq_true rfl)) _, by wram_simp [htn],
          by wram_simp [ht2n], htge, fun u v => by
          rw [Data.set_mem, htcap u v]
          by_cases hv : v.val < inst.n
          · have hiff : (u.val < ku ∨ u.val = ku ∧ v.val < inst.n) ↔ u.val < ku + 1 :=
              ⟨fun h => h.elim Nat.lt_succ_of_lt fun ⟨h1, _⟩ => h1 ▸ Nat.lt_succ_self ku,
               fun h => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).imp id fun h1 => ⟨h1, hv⟩⟩
            simp only [hiff, Nat.not_lt_zero, and_false, or_false]
          · simp only [hv, ↓reduceDIte, dite_eq_ite, ite_self]⟩)
      ⟨hx, hrN, hrTwoN, fun _ _ => rfl, fun u v => by simp [hcap0 u v]⟩
  refine ⟨y, hy_ex.mono ?_, hy_c, hy_n, hy_2n, hy_ge, fun u v => ?_⟩
  · rw [Nat.mul_add, Nat.mul_comm inst.n (9 + 2), Nat.mul_left_comm, ← Nat.mul_assoc,
      Nat.mul_comm inst.n 6]
  · simpa only [Nat.not_lt_zero, and_false, or_false, and_self] using hy_cap u v

private def phase1CapFn (m : ℕ) (u w' : Fin (inst.n + 1)) : ℕ :=
  if hu : u.val < inst.n then
    if hw' : w'.val < inst.n then inst.cap ⟨u.val, hu⟩ ⟨w'.val, hw'⟩
    else if u.val < m ∧ inst.balance ⟨u.val, hu⟩ < 0 then
      (-inst.balance ⟨u.val, hu⟩).toNat else 0
  else if hw' : w'.val < inst.n then
    if w'.val < m ∧ 0 < inst.balance ⟨w'.val, hw'⟩ then (inst.balance ⟨w'.val, hw'⟩).toNat
    else 0
  else 0

private def phase1CostFn (m : ℕ) (u w' : Fin (inst.n + 1)) : ℕ :=
  if hu : u.val < inst.n then
    if w'.val < inst.n then 0
    else if u.val < m ∧ inst.balance ⟨u.val, hu⟩ < 0 then 2 * (inst.n + 2) + 1 else 0
  else if hw' : w'.val < inst.n then
    if w'.val < m ∧ 0 < inst.balance ⟨w'.val, hw'⟩ then 2 * (inst.n + 2) + 1 else 0
  else 0

private def phase1ArtWriteMem (n r_w c_w vcap vcost : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  Function.update (Function.update mem (capAddr n + (r_w * (n + 1) + c_w)) vcap)
    (scCostAddr n + (r_w * (n + 1) + c_w)) vcost

private theorem phase1Art_cell_eq {k : ℕ} (hlt : k < inst.n) (u w' : Fin (inst.n + 1))
    (hnp : ¬ (u.val = inst.n ∧ w'.val = k ∧ 0 < inst.balance ⟨k, hlt⟩))
    (hnn : ¬ (u.val = k ∧ w'.val = inst.n ∧ inst.balance ⟨k, hlt⟩ < 0)) :
    phase1CapFn inst k u w' = phase1CapFn inst (k + 1) u w' ∧
    phase1CostFn inst k u w' = phase1CostFn inst (k + 1) u w' := by
  dsimp only [phase1CapFn, phase1CostFn]
  by_cases hu : u.val < inst.n <;> by_cases hw' : w'.val < inst.n
  · simp [hu, hw']
  · simp only [hu, hw', ↓reduceDIte, ↓reduceIte]
    have hw_eq : w'.val = inst.n := Nat.le_antisymm (Nat.le_of_lt_succ w'.isLt) (not_lt.mp hw')
    have hiff : (u.val < k ∧ inst.balance ⟨u.val, hu⟩ < 0) ↔
        (u.val < k + 1 ∧ inst.balance ⟨u.val, hu⟩ < 0) :=
      ⟨fun ⟨h1, h2⟩ => ⟨Nat.lt_succ_of_lt h1, h2⟩, fun ⟨h1, h2⟩ =>
        ⟨(Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1)).resolve_right fun he =>
          hnn ⟨he, hw_eq, (Fin.ext he.symm : (⟨k, hlt⟩ : Fin inst.n) = ⟨u.val, hu⟩) ▸ h2⟩, h2⟩⟩
    simp only [hiff, and_self]
  · simp only [hu, hw', ↓reduceDIte]
    have hu_eq : u.val = inst.n := Nat.le_antisymm (Nat.le_of_lt_succ u.isLt) (not_lt.mp hu)
    have hiff : (w'.val < k ∧ 0 < inst.balance ⟨w'.val, hw'⟩) ↔
        (w'.val < k + 1 ∧ 0 < inst.balance ⟨w'.val, hw'⟩) :=
      ⟨fun ⟨h1, h2⟩ => ⟨Nat.lt_succ_of_lt h1, h2⟩, fun ⟨h1, h2⟩ =>
        ⟨(Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1)).resolve_right fun he =>
          hnp ⟨hu_eq, he, (Fin.ext he.symm : (⟨k, hlt⟩ : Fin inst.n) = ⟨w'.val, hw'⟩) ▸ h2⟩, h2⟩⟩
    simp only [hiff, and_self]
  · simp [hu, hw']

private theorem phase1Art_write_mem {k : ℕ} (hlt : k < inst.n) (isPos : Bool)
    (hbal : if isPos then 0 < inst.balance ⟨k, hlt⟩ else inst.balance ⟨k, hlt⟩ < 0)
    {mem : ℕ → ℕ}
    (hfl : ∀ u w' : Fin (inst.n + 1), mem (flowAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = 0)
    (hcap : ∀ u w' : Fin (inst.n + 1),
      mem (capAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = phase1CapFn inst k u w')
    (hcost : ∀ u w' : Fin (inst.n + 1),
      mem (scCostAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = phase1CostFn inst k u w') :
    (∀ u w' : Fin (inst.n + 1),
      phase1ArtWriteMem inst.n (cond isPos inst.n k) (cond isPos k inst.n)
          (inst.balance ⟨k, hlt⟩).natAbs (2 * (inst.n + 2) + 1) mem
        (flowAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = 0) ∧
    (∀ u w' : Fin (inst.n + 1),
      phase1ArtWriteMem inst.n (cond isPos inst.n k) (cond isPos k inst.n)
          (inst.balance ⟨k, hlt⟩).natAbs (2 * (inst.n + 2) + 1) mem
        (capAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = phase1CapFn inst (k + 1) u w') ∧
    (∀ u w' : Fin (inst.n + 1),
      phase1ArtWriteMem inst.n (cond isPos inst.n k) (cond isPos k inst.n)
          (inst.balance ⟨k, hlt⟩).natAbs (2 * (inst.n + 2) + 1) mem
        (scCostAddr inst.n + (u.val * (inst.n + 1) + w'.val)) =
          phase1CostFn inst (k + 1) u w') := by
  set r_w := cond isPos inst.n k
  set c_w := cond isPos k inst.n
  have hr_w : r_w < inst.n + 1 := isPos.casesOn (motive := fun b => cond b inst.n k < inst.n + 1)
    (Nat.lt_succ_of_lt hlt) (Nat.lt_succ_self _)
  have hc_w : c_w < inst.n + 1 := isPos.casesOn (motive := fun b => cond b k inst.n < inst.n + 1)
    (Nat.lt_succ_self _) (Nat.lt_succ_of_lt hlt)
  have hcell : ∀ u w' : Fin (inst.n + 1),
      (u.val = r_w ∧ w'.val = c_w →
        (inst.balance ⟨k, hlt⟩).natAbs = phase1CapFn inst (k + 1) u w' ∧
        2 * (inst.n + 2) + 1 = phase1CostFn inst (k + 1) u w') ∧
      (¬ (u.val = r_w ∧ w'.val = c_w) →
        phase1CapFn inst k u w' = phase1CapFn inst (k + 1) u w' ∧
        phase1CostFn inst k u w' = phase1CostFn inst (k + 1) u w') := fun u w' => by
    cases isPos
    · simp only [Bool.false_eq_true, ↓reduceIte, r_w, c_w, Bool.cond_false] at hbal ⊢
      exact ⟨fun ⟨hu, hw'⟩ => ⟨by
          have heq : (inst.balance ⟨k, hlt⟩).natAbs = (-inst.balance ⟨k, hlt⟩).toNat :=
            Int.ofNat.inj ((Int.ofNat_natAbs_of_nonpos hbal.le).trans
              (Int.toNat_of_nonneg (Int.neg_nonneg_of_nonpos hbal.le)).symm)
          rw [heq]
          simp [phase1CapFn, hu, hw', hlt, hbal], by simp [phase1CostFn, hu, hw', hlt, hbal]⟩,
        fun hne => phase1Art_cell_eq inst hlt u w' (fun ⟨_, _, h3⟩ => lt_asymm hbal h3)
          (fun ⟨h1, h2, _⟩ => hne ⟨h1, h2⟩)⟩
    · simp only [↓reduceIte, r_w, c_w, Bool.cond_true] at hbal ⊢
      exact ⟨fun ⟨hu, hw'⟩ => ⟨by
          have heq : (inst.balance ⟨k, hlt⟩).natAbs = (inst.balance ⟨k, hlt⟩).toNat :=
            Int.ofNat.inj ((Int.natAbs_of_nonneg hbal.le).trans
              (Int.toNat_of_nonneg hbal.le).symm)
          rw [heq]
          simp [phase1CapFn, hu, hw', hlt, hbal], by simp [phase1CostFn, hu, hw', hlt, hbal]⟩,
        fun hne => phase1Art_cell_eq inst hlt u w' (fun ⟨h1, h2, _⟩ => hne ⟨h1, h2⟩)
          (fun ⟨_, _, h3⟩ => lt_asymm hbal h3)⟩
  have hlt_off := List.mul_add_lt_sq hr_w hc_w
  refine ⟨fun u w' => by
      dsimp only [phase1ArtWriteMem]
      rw [Function.update_of_ne (Ne.symm (scCost_ne_flow hlt_off)),
        Function.update_of_ne (Ne.symm (cap_ne_flow hlt_off))]
      exact hfl u w',
    fun u w' => by
      obtain ⟨heq_case, hne_case⟩ := hcell u w'
      dsimp only [phase1ArtWriteMem]
      rw [Function.update_of_ne (cap_ne_scCost (List.mul_add_lt_sq u.isLt w'.isLt))]
      by_cases heq : u.val = r_w ∧ w'.val = c_w
      · rw [heq.1, heq.2, Function.update_self]
        exact (heq_case heq).1
      · rw [Function.update_of_ne
            (fun h => rowMajor_ne_of_ne hr_w hc_w heq (Nat.add_left_cancel h)), hcap u w']
        exact (hne_case heq).1,
    fun u w' => by
      obtain ⟨heq_case, hne_case⟩ := hcell u w'
      dsimp only [phase1ArtWriteMem]
      by_cases heq : u.val = r_w ∧ w'.val = c_w
      · rw [heq.1, heq.2, Function.update_self]
        exact (heq_case heq).2
      · rw [Function.update_of_ne
            (fun h => rowMajor_ne_of_ne hr_w hc_w heq (Nat.add_left_cancel h)),
          Function.update_of_ne (Ne.symm (cap_ne_scCost hlt_off)), hcost u w']
        exact (hne_case heq).2⟩

private theorem phase1CapCost_eq_phase1Network (u v : Fin (inst.n + 1)) :
    phase1CapFn inst inst.n u v = (phase1Network inst).cap u v ∧
    phase1CostFn inst inst.n u v =
      Signed.encode ((scaledNetwork (phase1Network inst)).cost u v) := by
  have henc : Signed.encode (((inst.n + 1 + 1 : ℕ) : ℤ) * (-1)) = 2 * (inst.n + 2) + 1 := by
    rw [Int.mul_neg_one]
    have hneg : -((inst.n + 2 : ℕ) : ℤ) < 0 :=
      neg_lt_zero.mpr (Int.natCast_pos.mpr (Nat.succ_pos _))
    simp only [Signed.encode, hneg, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
  refine ⟨by by_cases hu : u.val < inst.n <;> by_cases hv : v.val < inst.n <;>
      simp [phase1CapFn, phase1Network, hu, hv], ?_⟩
  unfold phase1CostFn scaledNetwork phase1Network
  simp only [Fintype.card_fin]
  by_cases hu : u.val < inst.n <;> by_cases hv : v.val < inst.n
  · simp [hu, hv, Signed.encode]
  · simp only [hu, hv, ↓reduceDIte, ↓reduceIte, true_and]
    by_cases hneg : inst.balance ⟨u.val, hu⟩ < 0
    · simp only [hneg, ↓reduceIte, henc]
    · simp [hneg, Signed.encode]
  · simp only [hu, hv, ↓reduceDIte, true_and]
    by_cases hpos : 0 < inst.balance ⟨v.val, hv⟩
    · simp only [hpos, ↓reduceIte, henc]
    · simp [hpos, Signed.encode]
  · simp [hu, hv, Signed.encode]

private theorem phase1ArtBody_spec (hw : Fits w inst.wordBound) (hin : InputFits w inst.encode)
    {k : ℕ} (hlt : k < inst.n) {s : Data 38} (hsc : CtxInv inst s)
    (hsn : s.regs rN = inst.n + 1) (hs2n : s.regs rTwoN = 2 * (inst.n + 1))
    (hsdel : s.regs rDelta = 2 * (inst.n + 2) + 1) (hk : s.regs rV = k)
    (hsfl : ∀ u w' : Fin (inst.n + 1),
      s.mem (flowAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = 0)
    (hscap : ∀ u w' : Fin (inst.n + 1),
      s.mem (capAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = phase1CapFn inst k u w')
    (hscost : ∀ u w' : Fin (inst.n + 1),
      s.mem (scCostAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = phase1CostFn inst k u w') :
    ∃ s', ExecWithin w phase1ArtBody s s' 18 ∧
      CtxInv inst s' ∧ s'.regs rN = inst.n + 1 ∧ s'.regs rTwoN = 2 * (inst.n + 1) ∧
      s'.regs rDelta = 2 * (inst.n + 2) + 1 ∧ s'.regs rV = k + 1 ∧
      (∀ u w' : Fin (inst.n + 1),
        s'.mem (flowAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = 0) ∧
      (∀ u w' : Fin (inst.n + 1),
        s'.mem (capAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = phase1CapFn inst (k + 1) u w') ∧
      (∀ u w' : Fin (inst.n + 1),
        s'.mem (scCostAddr inst.n + (u.val * (inst.n + 1) + w'.val)) =
          phase1CostFn inst (k + 1) u w') := by
  let v : Fin inst.n := ⟨k, hlt⟩
  obtain ⟨hf_ibk, hf_mag, hf_sgn⟩ := fits_balance_parts inst hw hin v
  have hmem_v : s.mem (inBalAddr inst.n + k) = Signed.encode (inst.balance v) := hsc.mem_bal v
  have hf_ibk' : Fits w (inBalAddr inst.n + k) := hf_ibk
  have hlt_kn := List.mul_add_lt_sq (Nat.lt_succ_of_lt hlt) (Nat.lt_succ_self _)
  have hlt_nk := List.mul_add_lt_sq (Nat.lt_succ_self _) (Nat.lt_succ_of_lt hlt)
  unfold phase1ArtBody
  rcases lt_trichotomy (inst.balance v) 0 with hneg | hbal0 | hpos
  · have hge1 := Nat.le_add_right (capAddr inst.n) (k * (inst.n + 1) + inst.n)
    have hge2 := capAddr_le_scCostAddr inst.n (k * (inst.n + 1) + inst.n)
    have hf_1 : Fits w 1 := by simpa only [hneg, ↓reduceIte] using hf_sgn
    wram_exec (disch := first | assumption | exact Nat.le_refl _ | exact Nat.le_of_ble_eq_true rfl)
      [hk, hsc.hrInBal, hmem_v, hsc.hcTwo, hsc.hcZero, hsc.hrNOrig, hsn, hsc.hbaseCap,
        hsc.hbaseScCost, hsdel, hsc.hcOne, Signed.encode_div_two, Signed.encode_mod_two, hneg,
        Int.natAbs_pos.mpr (ne_of_lt hneg), hf_ibk', hf_mag, hf_1,
        fits_addr_of_le_sq hw ((Nat.le_add_right _ _).trans hlt_kn.le),
        fits_addr_of_le_sq hw hlt_kn.le, fits_capAddr_add hw hlt_kn.le,
        fits_scCostAddr_add hw hlt_kn.le, fits_lt_2n_of_lt_n hw hlt]
    refine ⟨by ctxPreserve, by wram_simp [hsn], by wram_simp [hs2n], by wram_simp [hsdel],
      by wram_simp, ?_⟩
    simpa only [phase1ArtWriteMem, Data.set_mem, Data.write_mem, Bool.cond_false] using
      phase1Art_write_mem inst hlt false hneg hsfl hscap hscost
  · have hnot_neg : ¬ inst.balance v < 0 := fun h => lt_irrefl 0 (hbal0 ▸ h)
    have hf_0 : Fits w 0 := by simpa only [hnot_neg, ↓reduceIte] using hf_sgn
    wram_exec (disch := first | assumption | exact Nat.le_refl _ | exact Nat.le_of_ble_eq_true rfl)
      [hk, hsc.hrInBal, hmem_v, hsc.hcTwo, hsc.hcZero, hsc.hcOne, Signed.encode_div_two,
        Signed.encode_mod_two, hnot_neg, (congrArg Int.natAbs hbal0 : (inst.balance v).natAbs = 0),
        hf_ibk', hf_mag, hf_0, fits_lt_2n_of_lt_n hw hlt]
    have hcell0 (u w' : Fin (inst.n + 1)) := phase1Art_cell_eq inst hlt u w'
      (fun ⟨_, _, h⟩ => by simp [v, hbal0] at h) (fun ⟨_, _, h⟩ => by simp [v, hbal0] at h)
    exact ⟨by ctxPreserve, by wram_simp [hsn], by wram_simp [hs2n], by wram_simp [hsdel],
      by wram_simp, hsfl,
      fun u w' => by simpa only [Data.set_mem, hscap u w'] using (hcell0 u w').1,
      fun u w' => by simpa only [Data.set_mem, hscost u w'] using (hcell0 u w').2⟩
  · have hnot_neg : ¬ inst.balance v < 0 := not_lt_of_gt hpos
    have hge1 := Nat.le_add_right (capAddr inst.n) (inst.n * (inst.n + 1) + k)
    have hge2 := capAddr_le_scCostAddr inst.n (inst.n * (inst.n + 1) + k)
    have hf_0 : Fits w 0 := by simpa only [hnot_neg, ↓reduceIte] using hf_sgn
    wram_exec (disch := first | assumption | exact Nat.le_refl _ | exact Nat.le_of_ble_eq_true rfl)
      [hk, hsc.hrInBal, hmem_v, hsc.hcTwo, hsc.hcZero, hsc.hrNOrig, hsn, hsc.hbaseCap,
        hsc.hbaseScCost, hsdel, hsc.hcOne, Signed.encode_div_two, Signed.encode_mod_two, hnot_neg,
        Int.natAbs_pos.mpr (ne_of_gt hpos), hf_ibk', hf_mag, hf_0,
        fits_addr_of_le_sq hw ((Nat.le_add_right _ _).trans hlt_nk.le),
        fits_addr_of_le_sq hw hlt_nk.le, fits_capAddr_add hw hlt_nk.le,
        fits_scCostAddr_add hw hlt_nk.le, fits_lt_2n_of_lt_n hw hlt]
    refine ⟨by ctxPreserve, by wram_simp [hsn], by wram_simp [hs2n], by wram_simp [hsdel],
      by wram_simp, ?_⟩
    simpa only [phase1ArtWriteMem, Data.set_mem, Data.write_mem, Bool.cond_true] using
      phase1Art_write_mem inst hlt true hpos hsfl hscap hscost

private theorem phase1ArtLoop_spec (hw : Fits w inst.wordBound) (hin : InputFits w inst.encode)
    {x : Data 38} (hx : CtxInv inst x) (hrN : x.regs rN = inst.n + 1)
    (hrTwoN : x.regs rTwoN = 2 * (inst.n + 1))
    (hrDel : x.regs rDelta = 2 * (inst.n + 2) + 1) (hrV : x.regs rV = 0)
    (hcap0 : ∀ u v : Fin (inst.n + 1),
      x.mem (capAddr inst.n + (u.val * (inst.n + 1) + v.val)) =
        if hu : u.val < inst.n then
          if hv : v.val < inst.n then inst.cap ⟨u.val, hu⟩ ⟨v.val, hv⟩ else 0
        else 0)
    (hcost0 : ∀ u v : Fin (inst.n + 1),
      x.mem (scCostAddr inst.n + (u.val * (inst.n + 1) + v.val)) = 0)
    (hflow0 : ∀ u v : Fin (inst.n + 1),
      x.mem (flowAddr inst.n + (u.val * (inst.n + 1) + v.val)) = 0) :
    ∃ y, ExecWithin w (Code.loop (.lt rV rNOrig) phase1ArtBody) x y (20 * inst.n + 2) ∧
      CtxInv inst y ∧ y.regs rN = inst.n + 1 ∧ y.regs rTwoN = 2 * (inst.n + 1) ∧
      WorkRep inst.n (inst.n + 1) (phase1Network inst)
        ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩ y.mem := by
  let P (k : ℕ) (s : Data 38) : Prop :=
    CtxInv inst s ∧ s.regs rN = inst.n + 1 ∧ s.regs rTwoN = 2 * (inst.n + 1) ∧
    s.regs rDelta = 2 * (inst.n + 2) + 1 ∧
    (∀ u v : Fin (inst.n + 1), s.mem (flowAddr inst.n + (u.val * (inst.n + 1) + v.val)) = 0) ∧
    (∀ u v : Fin (inst.n + 1),
      s.mem (capAddr inst.n + (u.val * (inst.n + 1) + v.val)) = phase1CapFn inst k u v) ∧
    (∀ u v : Fin (inst.n + 1),
      s.mem (scCostAddr inst.n + (u.val * (inst.n + 1) + v.val)) = phase1CostFn inst k u v)
  obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, _, hy_fl, hy_cap, hy_cost⟩ :=
    exec_loop_count_zero w phase1ArtBody rV 18 P (fun _ _ h => h.1.hrNOrig)
      (fun k s hlt hk ⟨hsc, hsn, hs2n, hsdel, hsfl, hscap, hscost⟩ => by
        obtain ⟨s', hs'_ex, hs'_c, hs'_n, hs'_2n, hs'_del, hs'_v, hs'_fl, hs'_cap, hs'_cost⟩ :=
          phase1ArtBody_spec inst hw hin hlt hsc hsn hs2n hsdel hk hsfl hscap hscost
        exact ⟨s', hs'_ex, ⟨hs'_c, hs'_n, hs'_2n, hs'_del, hs'_fl, hs'_cap, hs'_cost⟩, hs'_v⟩)
      hrV ⟨hx, hrN, hrTwoN, hrDel, hflow0,
        fun u v => by simpa [phase1CapFn] using hcap0 u v,
        fun u v => by simpa [phase1CostFn] using hcost0 u v⟩
  exact ⟨y, hy_ex.mono (Nat.mul_comm inst.n 20 ▸ Nat.le_refl _), hy_c, hy_n, hy_2n,
    ⟨fun u v => (hy_cap u v).trans (phase1CapCost_eq_phase1Network inst u v).1,
     fun u v => (hy_cost u v).trans (phase1CapCost_eq_phase1Network inst u v).2, hy_fl⟩⟩

theorem phase1PrepCode_spec (hw : Fits w inst.wordBound) (hin : InputFits w inst.encode)
    {x : Data 38} (hx : CtxInv inst x) :
    ∃ y, ExecWithin w phase1PrepCode x y
        (25 * (inst.n + 1) * (inst.n + 1) + 30 * (inst.n + 1) + 20) ∧
      CtxInv inst y ∧ y.regs rN = inst.n + 1 ∧ y.regs rTwoN = 2 * (inst.n + 1) ∧
      WorkRep inst.n (inst.n + 1) (phase1Network inst)
        ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩ y.mem := by
  have h1 : ∃ x₁, ExecWithin w phase1PrepInit x x₁ 4 ∧ CtxInv inst x₁ ∧
      x₁.regs rN = inst.n + 1 ∧ x₁.regs rTwoN = 2 * (inst.n + 1) ∧
      x₁.regs rRc = (inst.n + 1) * (inst.n + 1) ∧ x₁.regs rIdx = 0 := by
    wram_exec (disch := first | assumption | exact Nat.le_refl _)
      [phase1PrepInit, hx.hrNOrig, hx.hcOne, hx.hcZero, (Nat.two_mul (inst.n + 1)).symm,
        fits_addr_of_le_sq hw (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),
        fits_addr_of_le_2n hw (k := 2 * (inst.n + 1)) (by rw [Nat.mul_add, Nat.mul_one]),
        fits_addr_of_le_sq hw le_rfl]
    exact ⟨by ctxPreserve, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_n, hx₁_2n, hx₁_rc, hx₁_idx⟩ := h1
  obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_n, hx₂_2n, hx₂_z⟩ :=
    phase1ZeroLoop_spec inst hw hx₁_c hx₁_n hx₁_2n hx₁_rc hx₁_idx
  obtain ⟨x₃, hx₃_ex, hx₃_c, hx₃_n, hx₃_2n, hx₃_ge, hx₃_cap⟩ :=
    phase1CopyLoop_spec inst hw hx₂_c hx₂_n hx₂_2n
      fun u v => (hx₂_z _ (List.mul_add_lt_sq u.isLt v.isLt)).1
  have hf_2n5 : Fits w (2 * (inst.n + 2) + 1) := fits_addr hw (by
    rw [Nat.pow_two, Nat.mul_add 2 (inst.n + 1) 1, Nat.add_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul (Nat.le_of_ble_eq_true rfl : 2 ≤ 16)
      (Nat.le_mul_of_pos_right (inst.n + 1) (Nat.succ_pos _))) (Nat.le_of_ble_eq_true rfl))
  have h4 : ∃ x₄, ExecWithin w phase1ArtInit x₃ x₄ 4 ∧ CtxInv inst x₄ ∧ x₄.mem = x₃.mem ∧
      x₄.regs rN = inst.n + 1 ∧ x₄.regs rTwoN = 2 * (inst.n + 1) ∧
      x₄.regs rDelta = 2 * (inst.n + 2) + 1 ∧ x₄.regs rV = 0 := by
    wram_exec (disch := first | assumption | exact Nat.le_refl _)
      [phase1ArtInit, hx₃_n, hx₃_c.hcOne, hx₃_c.hcZero, (Nat.two_mul (inst.n + 2)).symm,
        (hf_2n5.of_le (Nat.le_succ _)).of_le (Nat.le_mul_of_pos_left _ (Nat.succ_pos 1)),
        hf_2n5.of_le (Nat.le_succ _), hf_2n5]
    exact ⟨by ctxPreserve, rfl, by wram_simp [hx₃_n], by wram_simp [hx₃_2n],
      by wram_simp, by wram_simp⟩
  obtain ⟨x₄, hx₄_ex, hx₄_c, hx₄_mem, hx₄_n, hx₄_2n, hx₄_del, hx₄_v⟩ := h4
  obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_rep⟩ :=
    phase1ArtLoop_spec inst hw hin hx₄_c hx₄_n hx₄_2n hx₄_del hx₄_v
      (fun u v => hx₄_mem ▸ hx₃_cap u v)
      (fun u v => (hx₄_mem ▸ hx₃_ge _ (Nat.le_add_right _ _)).trans
        (hx₂_z _ (List.mul_add_lt_sq u.isLt v.isLt)).2.1)
      (fun u v => (hx₄_mem ▸ hx₃_ge _ ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))).trans
        (hx₂_z _ (List.mul_add_lt_sq u.isLt v.isLt)).2.2)
  refine ⟨y, (hx₁_ex.seq (hx₂_ex.seq (hx₃_ex.seq (hx₄_ex.seq hy_ex)))).mono ?_,
    hy_c, hy_n, hy_2n, hy_rep⟩
  have hsq : inst.n * inst.n ≤ (inst.n + 1) * (inst.n + 1) :=
    Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  simp only [Nat.mul_assoc]
  omega

private theorem checkArcSatCode_spec (hw : Fits w inst.wordBound)
    {f : Pseudoflow (phase1Network inst)} {rRow rCol : Fin 38}
    (a b : Fin (inst.n + 1)) (P : Prop) [Decidable P]
    {s : Data 38} (hsc : CtxInv inst s)
    (hrep : WorkRep inst.n (inst.n + 1) (phase1Network inst) f s.mem)
    (hsn : s.regs rN = inst.n + 1) (hrow : s.regs rRow = a.val) (hcol : s.regs rCol = b.val)
    (hrel : s.regs rRel = if P then 1 else 0) (hcol_ne : rCol ≠ rIdx) :
    ∃ s', ExecWithin w (checkArcSatCode rRow rCol) s s' 9 ∧
      CtxInv inst s' ∧ s'.mem = s.mem ∧ RegFrame [rIdx, rAddr, rAddr2, rEx, rRel] s s' ∧
      s'.regs rRel = if P ∧ f.toFun a b = (phase1Network inst).cap a b then 1 else 0 := by
  have hlt := List.mul_add_lt_sq a.isLt b.isLt
  have hf1 : Fits w (a.val * (inst.n + 1)) :=
    fits_addr_of_le_sq hw ((Nat.le_add_right _ _).trans hlt.le)
  have hf2 : Fits w (a.val * (inst.n + 1) + b.val) := fits_addr_of_le_sq hw hlt.le
  have hf3 : Fits w (flowAddr inst.n + (a.val * (inst.n + 1) + b.val)) :=
    fits_flowAddr_add hw hlt.le
  have hf4 : Fits w (capAddr inst.n + (a.val * (inst.n + 1) + b.val)) := fits_capAddr_add hw hlt.le
  unfold checkArcSatCode
  by_cases hsat : f.toFun a b = (phase1Network inst).cap a b
  · wram_exec (disch := first | assumption | exact Nat.le_refl _ | exact Nat.le_of_ble_eq_true rfl)
      [hrow, hsn, hcol, hcol_ne, hsc.hbaseFlow, hrep.hflow a b,
        hsc.hbaseCap, hrep.hcap a b, hsat, hf1, hf2, hf3, hf4]
    refine ⟨by ctxPreserve, rfl, by regFrame, ?_⟩
    wram_simp [hrel, hsat]
  · wram_exec (disch := first | assumption | exact Nat.le_refl _ | exact Nat.le_of_ble_eq_true rfl)
      [hrow, hsn, hcol, hcol_ne, hsc.hbaseFlow, hrep.hflow a b,
        hsc.hbaseCap, hrep.hcap a b, hsc.hcZero, hsat, hf1, hf2, hf3, hf4]
    refine ⟨by ctxPreserve, rfl, by regFrame, ?_⟩
    simp [hsat]

theorem phase1SatCheckCode_spec (hw : Fits w inst.wordBound)
    {f : Pseudoflow (phase1Network inst)} {x : Data 38}
    (hx : CtxInv inst x) (hrN : x.regs rN = inst.n + 1)
    (hrep : WorkRep inst.n (inst.n + 1) (phase1Network inst) f x.mem) :
    ∃ y, ExecWithin w phase1SatCheckCode x y (24 * inst.n + 6) ∧
      CtxInv inst y ∧ y.mem = x.mem ∧ y.regs rN = inst.n + 1 ∧
      y.regs rRel = if Phase1Saturated inst f.toFun then 1 else 0 := by
  let satAt (v : Fin inst.n) : Prop :=
    f.toFun (Fin.last inst.n) v.castSucc = (phase1Network inst).cap (Fin.last inst.n) v.castSucc ∧
      f.toFun v.castSucc (Fin.last inst.n) = (phase1Network inst).cap v.castSucc (Fin.last inst.n)
  let P (k : ℕ) (s : Data 38) : Prop :=
    CtxInv inst s ∧ s.mem = x.mem ∧ s.regs rN = inst.n + 1 ∧
    s.regs rRel = if ∀ v : Fin inst.n, v.val < k → satAt v then 1 else 0
  have hinit : ∃ x₁, ExecWithin (B := .standard) w (ram[ rRel ← cOne; rV ← cZero ]) x x₁ 2 ∧
      P 0 x₁ ∧ x₁.regs rV = 0 := by
    wram_exec (disch := first | assumption | exact Nat.le_refl _) [hx.hcOne, hx.hcZero]
    exact ⟨⟨by ctxPreserve, rfl, by wram_simp [hrN], by
      wram_simp
      simp⟩, by wram_simp⟩
  obtain ⟨x₁, hx₁_ex, hx₁_P, hx₁_v⟩ := hinit
  obtain ⟨y, hy_ex, hy_c, hy_mem, hy_n, hy_rel⟩ := exec_loop_count_zero w phase1SatCheckBody rV 20 P
    (fun _ _ h => h.1.hrNOrig)
    (fun k s hlt hk ⟨hsc, hsmem, hsn, hsrel⟩ => by
      let v : Fin inst.n := ⟨k, hlt⟩
      obtain ⟨s₁, hs₁_ex, hs₁_c, hs₁_mem, hs₁_fr, hs₁_rel⟩ :=
        checkArcSatCode_spec inst hw (rRow := rNOrig) (rCol := rV) (Fin.last inst.n) v.castSucc
          (∀ z : Fin inst.n, z.val < k → satAt z) hsc (hsmem.symm ▸ hrep) hsn
          hsc.hrNOrig hk hsrel (Fin.ne_of_val_ne (Nat.ne_of_beq_eq_false rfl))
      have hs₁_v := (hs₁_fr.apply rV (notMem rfl)).trans hk
      have hs₁_n := (hs₁_fr.apply rN (notMem rfl)).trans hsn
      obtain ⟨s₂, hs₂_ex, hs₂_c, hs₂_mem, hs₂_fr, hs₂_rel⟩ :=
        checkArcSatCode_spec inst hw (rRow := rV) (rCol := rNOrig) v.castSucc (Fin.last inst.n)
          ((∀ z : Fin inst.n, z.val < k → satAt z) ∧
            f.toFun (Fin.last inst.n) v.castSucc =
              (phase1Network inst).cap (Fin.last inst.n) v.castSucc)
          hs₁_c ((hs₁_mem.trans hsmem).symm ▸ hrep) hs₁_n hs₁_v hs₁_c.hrNOrig hs₁_rel
          (Fin.ne_of_val_ne (Nat.ne_of_beq_eq_false rfl))
      refine ⟨s₂.set rV (k + 1), (hs₁_ex.seq (hs₂_ex.seq (exec_inc_reg hs₂_c rV
          ((hs₂_fr.apply rV (notMem rfl)).trans hs₁_v) (fits_lt_2n_of_lt_n hw hlt)))).mono
          (Nat.le_of_ble_eq_true rfl),
        ⟨by ctxPreserve, hs₂_mem.trans (hs₁_mem.trans hsmem),
          by wram_simp [(hs₂_fr.apply rN (notMem rfl)).trans hs₁_n], ?_⟩, by wram_simp⟩
      rw [Data.set_regs_of_ne (Fin.ne_of_val_ne (Nat.ne_of_beq_eq_false rfl)), hs₂_rel]
      exact if_congr
        ⟨fun ⟨⟨hp, h1⟩, h2⟩ => (forall_fin_lt_succ_iff (P := satAt) hlt ⟨h1, h2⟩).mp hp,
          fun hall => ⟨⟨fun z hz => hall z (Nat.lt_succ_of_lt hz), (hall v (Nat.lt_succ_self k)).1⟩,
            (hall v (Nat.lt_succ_self k)).2⟩⟩ rfl rfl)
    hx₁_v hx₁_P
  refine ⟨y, (hx₁_ex.seq hy_ex).mono ?_, hy_c, hy_mem, hy_n,
    hy_rel.trans (if_congr ⟨fun h v => h v v.isLt, fun h v _ => h v⟩ rfl rfl)⟩
  rw [Nat.mul_comm inst.n (20 + 2), Nat.add_comm 2, Nat.add_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_of_ble_eq_true rfl))
    (Nat.le_of_ble_eq_true rfl)

end Phase1Prep

/-! ### Phase-II compaction and cost scaling -/

section Phase2Prep

private theorem encode_scaled_cost (n : ℕ) (c : ℤ) :
    ((Signed.encode c / 2) * (n + 1) + (Signed.encode c / 2) * (n + 1)) + Signed.encode c % 2 =
      Signed.encode (((n + 1 : ℕ) : ℤ) * c) := by
  rw [Signed.encode_div_two, Signed.encode_mod_two]
  unfold Signed.encode
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  have hpos : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := Int.natCast_pos.mpr (Nat.succ_pos n)
  have hlt : ((n + 1 : ℕ) : ℤ) * c < 0 ↔ c < 0 :=
    ⟨fun h => (mul_neg_iff.mp h).elim (fun ⟨_, hc⟩ => hc)
      (fun ⟨h1, _⟩ => absurd h1 (not_lt_of_gt hpos)),
     fun h => mul_neg_of_pos_of_neg hpos h⟩
  simp only [hlt, ← Nat.two_mul, Nat.mul_comm c.natAbs (n + 1)]

private theorem mul_add_lt_succ_sq {n a b : ℕ} (ha : a < n) (hb : b < n) :
    a * n + b < (n + 1) * (n + 1) :=
  (List.mul_add_lt_sq ha hb).trans_le (Nat.mul_le_mul (Nat.le_succ n) (Nat.le_succ n))

variable (inst : CostFlowInstance) {w : ℕ}

private theorem phase2CompactFlowPart_spec (hw : Fits w inst.wordBound)
    {f₀ : Pseudoflow inst.toCostNetwork} {ku kv : ℕ} (hult : ku < inst.n) (hvlt : kv < inst.n)
    {t : Data 38} (htc : CtxInv inst t) (htn : t.regs rN = inst.n + 1)
    (htu : t.regs rU = ku) (htv : t.regs rV = kv)
    (ht_done : ∀ u v : Fin inst.n, u.val < ku ∨ (u.val = ku ∧ v.val < kv) →
      t.mem (flowAddr inst.n + (u.val * inst.n + v.val)) = f₀.toFun u v ∧
      t.mem (capAddr inst.n + (u.val * inst.n + v.val)) = inst.cap u v ∧
      t.mem (scCostAddr inst.n + (u.val * inst.n + v.val)) =
        Signed.encode ((scaledNetwork inst.toCostNetwork).cost u v))
    (ht_todo : ∀ u v : Fin inst.n, (ku < u.val ∨ (u.val = ku ∧ kv ≤ v.val)) →
      t.mem (flowAddr inst.n + (u.val * (inst.n + 1) + v.val)) = f₀.toFun u v) :
    ∃ t₁, ExecWithin w phase2CompactFlowPart t t₁ 12 ∧
      CtxInv inst t₁ ∧ t₁.regs rN = inst.n + 1 ∧ t₁.regs rU = ku ∧ t₁.regs rV = kv ∧
      t₁.regs rIdx = ku * inst.n + kv ∧
      (∀ u v : Fin inst.n, u.val < ku ∨ (u.val = ku ∧ v.val < kv + 1) →
        t₁.mem (flowAddr inst.n + (u.val * inst.n + v.val)) = f₀.toFun u v ∧
        t₁.mem (capAddr inst.n + (u.val * inst.n + v.val)) = inst.cap u v) ∧
      (∀ u v : Fin inst.n, u.val < ku ∨ (u.val = ku ∧ v.val < kv) →
        t₁.mem (scCostAddr inst.n + (u.val * inst.n + v.val)) =
          Signed.encode ((scaledNetwork inst.toCostNetwork).cost u v)) ∧
      (∀ u v : Fin inst.n, (ku < u.val ∨ (u.val = ku ∧ kv + 1 ≤ v.val)) →
        t₁.mem (flowAddr inst.n + (u.val * (inst.n + 1) + v.val)) = f₀.toFun u v) := by
  let u₀ : Fin inst.n := ⟨ku, hult⟩
  let v₀ : Fin inst.n := ⟨kv, hvlt⟩
  have hlt_src := List.mul_add_lt_sq (Nat.lt_succ_of_lt hult) (Nat.lt_succ_of_lt hvlt)
  have hlt_dst := mul_add_lt_succ_sq hult hvlt
  obtain ⟨hf_m0, hf_i0, hf_c0⟩ := fits_input_cap_read inst hw u₀ v₀
  have hge_fl := capAddr_le_flowAddr inst.n (ku * inst.n + kv)
  have hge_c := Nat.le_add_right (capAddr inst.n) (ku * inst.n + kv)
  have hmem_fl : t.mem (flowAddr inst.n + (ku * (inst.n + 1) + kv)) = f₀.toFun u₀ v₀ :=
    ht_todo u₀ v₀ (Or.inr ⟨rfl, le_rfl⟩)
  have hmem_c : t.mem (2 + (ku * inst.n + kv)) = inst.cap u₀ v₀ := htc.mem_cap u₀ v₀
  wram_exec (disch := first | assumption | exact Nat.le_refl _)
    [phase2CompactFlowPart, htu, htn, htv, htc.hbaseFlow, hmem_fl, htc.hrNOrig, htc.hcTwo, hmem_c,
      htc.hbaseCap, fits_addr_of_le_sq hw ((Nat.le_add_right _ _).trans hlt_src.le),
      fits_addr_of_le_sq hw hlt_src.le, fits_flowAddr_add hw hlt_src.le, hf_m0, hf_i0, hf_c0,
      fits_flowAddr_add hw hlt_dst.le, fits_capAddr_add hw hlt_dst.le]
  refine ⟨by ctxPreserve, by wram_simp [htn], by wram_simp [htu], by wram_simp [htv], by wram_simp,
    fun u v huv => ?_, fun u v huv => ?_, fun u v huv => ?_⟩
  · by_cases heq : u.val = ku ∧ v.val = kv
    · obtain ⟨rfl, rfl⟩ : u = u₀ ∧ v = v₀ := ⟨Fin.ext heq.1, Fin.ext heq.2⟩
      exact ⟨by
          rw [Data.write_mem_of_ne (Ne.symm (cap_ne_flow hlt_dst))]
          simp only [Data.set_mem]
          exact Data.write_mem_self _ _ _,
        by
          rw [Data.write_mem_self]
          exact (by ctxPreserve : CtxInv inst _).mem_cap u₀ v₀⟩
    · have hne := rowMajor_ne_of_ne hult hvlt heq
      obtain ⟨hp1, hp2, _⟩ := ht_done u v (huv.imp id fun ⟨h1, h2⟩ =>
        ⟨h1, (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2)).resolve_right fun h3 => heq ⟨h1, h3⟩⟩)
      exact ⟨by simpa only [Data.write_mem_of_ne (Ne.symm (cap_ne_flow hlt_dst)), Data.set_mem,
          Data.write_mem_of_ne (fun h => hne (Nat.add_left_cancel h))] using hp1,
        by simpa only [Data.write_mem_of_ne (fun h => hne (Nat.add_left_cancel h)), Data.set_mem,
          Data.write_mem_of_ne (cap_ne_flow (mul_add_lt_succ_sq u.isLt v.isLt))] using hp2⟩
  · rw [Data.write_mem_of_ne (Ne.symm (cap_ne_scCost hlt_dst))]
    simp only [Data.set_mem,
      Data.write_mem_of_ne (scCost_ne_flow (mul_add_lt_succ_sq u.isLt v.isLt))]
    exact (ht_done u v huv).2.2
  · have hgt_dst : ku * inst.n + kv < u.val * (inst.n + 1) + v.val := huv.elim
      (fun hgt => Nat.lt_of_lt_of_le (Nat.add_lt_add_left hvlt (ku * inst.n))
        ((Nat.succ_mul ku inst.n ▸ Nat.mul_le_mul_right inst.n (Nat.succ_le_of_lt hgt)).trans
          ((Nat.mul_le_mul_left u.val (Nat.le_succ _)).trans (Nat.le_add_right _ _))))
      (fun ⟨hu_eq, hge⟩ => by
        rw [hu_eq]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hge (ku * inst.n))
          (Nat.add_le_add_right (Nat.mul_le_mul_left ku (Nat.le_succ inst.n)) v.val))
    rw [Data.write_mem_of_ne (Ne.symm (cap_ne_flow hlt_dst))]
    simp only [Data.set_mem, Data.write_mem_of_ne (Nat.ne_of_gt (Nat.add_lt_add_left hgt_dst _))]
    exact ht_todo u v (huv.imp id fun ⟨h1, h2⟩ => ⟨h1, (Nat.le_succ kv).trans h2⟩)

private theorem phase2ScaleCostPart_spec (hw : Fits w inst.wordBound) (hn : 0 < inst.n)
    {f₀ : Pseudoflow inst.toCostNetwork} {ku kv : ℕ} (hult : ku < inst.n) (hvlt : kv < inst.n)
    {t₁ : Data 38} (ht₁_c : CtxInv inst t₁) (ht₁_n : t₁.regs rN = inst.n + 1)
    (ht₁_u : t₁.regs rU = ku) (ht₁_v : t₁.regs rV = kv)
    (ht₁_idx : t₁.regs rIdx = ku * inst.n + kv)
    (ht₁_fc : ∀ u v : Fin inst.n, u.val < ku ∨ (u.val = ku ∧ v.val < kv + 1) →
      t₁.mem (flowAddr inst.n + (u.val * inst.n + v.val)) = f₀.toFun u v ∧
      t₁.mem (capAddr inst.n + (u.val * inst.n + v.val)) = inst.cap u v)
    (ht₁_sc : ∀ u v : Fin inst.n, u.val < ku ∨ (u.val = ku ∧ v.val < kv) →
      t₁.mem (scCostAddr inst.n + (u.val * inst.n + v.val)) =
        Signed.encode ((scaledNetwork inst.toCostNetwork).cost u v))
    (ht₁_todo : ∀ u v : Fin inst.n, (ku < u.val ∨ (u.val = ku ∧ kv + 1 ≤ v.val)) →
      t₁.mem (flowAddr inst.n + (u.val * (inst.n + 1) + v.val)) = f₀.toFun u v) :
    ∃ t', ExecWithin w phase2ScaleCostPart t₁ t' 12 ∧
      CtxInv inst t' ∧ t'.regs rN = inst.n + 1 ∧ t'.regs rU = ku ∧ t'.regs rV = kv + 1 ∧
      (∀ u v : Fin inst.n, u.val < ku ∨ (u.val = ku ∧ v.val < kv + 1) →
        t'.mem (flowAddr inst.n + (u.val * inst.n + v.val)) = f₀.toFun u v ∧
        t'.mem (capAddr inst.n + (u.val * inst.n + v.val)) = inst.cap u v ∧
        t'.mem (scCostAddr inst.n + (u.val * inst.n + v.val)) =
          Signed.encode ((scaledNetwork inst.toCostNetwork).cost u v)) ∧
      (∀ u v : Fin inst.n, (ku < u.val ∨ (u.val = ku ∧ kv + 1 ≤ v.val)) →
        t'.mem (flowAddr inst.n + (u.val * (inst.n + 1) + v.val)) = f₀.toFun u v) := by
  let u₀ : Fin inst.n := ⟨ku, hult⟩
  let v₀ : Fin inst.n := ⟨kv, hvlt⟩
  have h2prod_le : (inst.cost u₀ v₀).natAbs * (inst.n + 1) +
      (inst.cost u₀ v₀).natAbs * (inst.n + 1) ≤
      2 * (12 * inst.n + 14) * (inst.n + 2) * (inst.maxAbsCost + 1) := by
    rw [← Nat.two_mul, Nat.mul_assoc (2 * (12 * inst.n + 14))]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right 2 (Nat.succ_pos _))
      ((Nat.mul_le_mul ((inst.cost_natAbs_le_maxAbsCost u₀ v₀).trans (Nat.le_succ _))
        (Nat.le_succ _)).trans (Nat.mul_comm _ _).le)
  have hlt_dst := mul_add_lt_succ_sq hult hvlt
  have hf_13 : Fits w ((inst.cost u₀ v₀).natAbs * (inst.n + 1) +
      (inst.cost u₀ v₀).natAbs * (inst.n + 1)) :=
    fits_val_of_cost_bound hw hn (h2prod_le.trans (Nat.le_add_right _ 2))
  have hf_ic : Fits w (inCostAddr inst.n + (ku * inst.n + kv)) :=
    (fits_capAddr_add hw (Nat.zero_le _)).of_le (by
      change 2 + inst.n * inst.n + (ku * inst.n + kv) ≤ 2 + 2 * inst.n * inst.n + inst.n + 0
      rw [Nat.add_zero, Nat.mul_assoc 2, Nat.two_mul, ← Nat.add_assoc 2]
      exact (Nat.add_le_add_left (List.mul_add_lt_sq hult hvlt).le _).trans (Nat.le_add_right _ _))
  have hf_sgnc : Fits w (if inst.cost u₀ v₀ < 0 then 1 else 0) := by
    split_ifs <;> exact fits_addr hw
      ((Nat.le_of_ble_eq_true rfl : _ ≤ 32).trans (Nat.le_add_left 32 _))
  have hf_enc : Fits w ((inst.cost u₀ v₀).natAbs * (inst.n + 1) +
      (inst.cost u₀ v₀).natAbs * (inst.n + 1) + (if inst.cost u₀ v₀ < 0 then 1 else 0)) :=
    fits_val_of_cost_bound hw hn (Nat.add_le_add h2prod_le (by
      split_ifs <;> exact Nat.le_of_ble_eq_true rfl))
  have hmem_c : t₁.mem (inCostAddr inst.n + (ku * inst.n + kv)) = Signed.encode (inst.cost u₀ v₀) :=
    ht₁_c.mem_cost u₀ v₀
  have hge_sc := capAddr_le_scCostAddr inst.n (ku * inst.n + kv)
  wram_exec (disch := first | assumption | exact Nat.le_refl _)
    [phase2ScaleCostPart, ht₁_c.hrInCost, ht₁_idx, hmem_c, ht₁_c.hcTwo, ht₁_n, ht₁_c.hbaseScCost,
      ht₁_v, ht₁_c.hcOne, Signed.encode_div_two, Signed.encode_mod_two, hf_ic,
      (hf_13.of_le (Nat.le_add_right _ _)).of_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),
      hf_sgnc, hf_13.of_le (Nat.le_add_right _ _), hf_13, hf_enc,
      fits_scCostAddr_add hw hlt_dst.le, fits_lt_2n_of_lt_n hw hvlt]
  refine ⟨by ctxPreserve, by wram_simp [ht₁_n], by wram_simp [ht₁_u], by wram_simp,
    fun u v huv => ⟨?_, ?_, ?_⟩, fun u v huv => ?_⟩
  · rw [Data.set_mem, Data.write_mem_of_ne (Ne.symm (scCost_ne_flow hlt_dst))]
    simpa only [Data.set_mem] using (ht₁_fc u v huv).1
  · rw [Data.set_mem, Data.write_mem_of_ne (cap_ne_scCost (mul_add_lt_succ_sq u.isLt v.isLt))]
    simpa only [Data.set_mem] using (ht₁_fc u v huv).2
  · by_cases heq : u.val = ku ∧ v.val = kv
    · obtain ⟨rfl, rfl⟩ : u = u₀ ∧ v = v₀ := ⟨Fin.ext heq.1, Fin.ext heq.2⟩
      rw [Data.set_mem, Data.write_mem_self]
      simpa only [scaledNetwork, Fintype.card_fin, CostFlowInstance.toCostNetwork,
        Signed.encode_div_two, Signed.encode_mod_two] using
        encode_scaled_cost inst.n (inst.cost u₀ v₀)
    · rw [Data.set_mem, Data.write_mem_of_ne (fun h =>
        rowMajor_ne_of_ne hult hvlt heq (Nat.add_left_cancel h))]
      simpa only [Data.set_mem] using ht₁_sc u v (huv.imp id fun ⟨h1, h2⟩ =>
        ⟨h1, (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2)).resolve_right fun h3 => heq ⟨h1, h3⟩⟩)
  · rw [Data.set_mem, Data.write_mem_of_ne (Ne.symm (scCost_ne_flow hlt_dst))]
    simpa only [Data.set_mem] using ht₁_todo u v huv

theorem phase2PrepCode_spec (hw : Fits w inst.wordBound) (hn : 0 < inst.n)
    {f₁ : Pseudoflow (phase1Network inst)} {x : Data 38} (hx : CtxInv inst x)
    (hrN : x.regs rN = inst.n + 1)
    (hrep : WorkRep inst.n (inst.n + 1) (phase1Network inst) f₁ x.mem) :
    ∃ y, ExecWithin w phase2PrepCode x y (26 * inst.n * inst.n + 10 * inst.n + 8) ∧
      CtxInv inst y ∧ y.regs rN = inst.n ∧ y.regs rTwoN = 2 * inst.n ∧
      WorkRep inst.n inst.n inst.toCostNetwork (restrictPhase1Pseudoflow inst f₁) y.mem := by
  set f₀ : Pseudoflow inst.toCostNetwork := restrictPhase1Pseudoflow inst f₁
  let P (ku kv : ℕ) (t : Data 38) : Prop :=
    CtxInv inst t ∧ t.regs rN = inst.n + 1 ∧
    (∀ u v : Fin inst.n, u.val < ku ∨ (u.val = ku ∧ v.val < kv) →
      t.mem (flowAddr inst.n + (u.val * inst.n + v.val)) = f₀.toFun u v ∧
      t.mem (capAddr inst.n + (u.val * inst.n + v.val)) = inst.cap u v ∧
      t.mem (scCostAddr inst.n + (u.val * inst.n + v.val)) =
        Signed.encode ((scaledNetwork inst.toCostNetwork).cost u v)) ∧
    (∀ u v : Fin inst.n, (ku < u.val ∨ (u.val = ku ∧ kv ≤ v.val)) →
      t.mem (flowAddr inst.n + (u.val * (inst.n + 1) + v.val)) = f₀.toFun u v)
  obtain ⟨x₁, hx₁_ex, hx₁_c, _, hx₁_done, _⟩ :=
    exec_loop_2d w hw (rLim := rNOrig) (bound := inst.n) (Nat.le_succ _) phase2CompactRowBody 24 P
      (fun _ _ _ h => h.1) (fun _ _ _ h => h.1.hrNOrig)
      (fun s ⟨hc, hn, hd, ht⟩ => ⟨hc.set (Or.inr (Nat.le_of_ble_eq_true rfl)) _,
        by wram_simp [hn], hd, ht⟩)
      (fun _ s _ _ ⟨hc, hn, hd, ht⟩ => ⟨hc.set (Or.inr (Nat.le_of_ble_eq_true rfl)) _,
        by wram_simp [hn], hd, ht⟩)
      (fun ku kv t hult hvlt htu hkv ⟨htc, htn, htd, htt⟩ => by
        obtain ⟨t₁, ht₁_ex, ht₁_c, ht₁_n, ht₁_u, ht₁_v, ht₁_idx, ht₁_fc, ht₁_sc, ht₁_todo⟩ :=
          phase2CompactFlowPart_spec inst hw hult hvlt htc htn htu hkv htd htt
        obtain ⟨t', ht'_ex, ht'_c, ht'_n, ht'_u, ht'_v, ht'_done, ht'_todo⟩ :=
          phase2ScaleCostPart_spec inst hw hn hult hvlt ht₁_c ht₁_n ht₁_u ht₁_v ht₁_idx
            ht₁_fc ht₁_sc ht₁_todo
        exact ⟨t', (ht₁_ex.seq ht'_ex).mono (Nat.le_refl _),
          ⟨ht'_c, ht'_n, ht'_done, ht'_todo⟩, ht'_u, ht'_v⟩)
      (fun ku t _ _ ⟨htc, htn, htd, htt⟩ =>
        ⟨htc.set (Or.inr (Nat.le_of_ble_eq_true rfl)) _, by wram_simp [htn],
          fun u v huv => htd u v (huv.elim
            (fun h => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).imp id fun he => ⟨he, v.isLt⟩)
            fun ⟨_, h⟩ => absurd h (Nat.not_lt_zero _)),
          fun u v huv => htt u v (Or.inl (huv.elim Nat.lt_of_succ_lt fun ⟨h, _⟩ =>
            h ▸ Nat.lt_succ_self ku))⟩)
      ⟨hx, hrN, fun _ _ h => h.elim (fun h1 => absurd h1 (Nat.not_lt_zero _))
        fun ⟨_, h2⟩ => absurd h2 (Nat.not_lt_zero _),
        fun u v _ => hrep.hflow u.castSucc v.castSucc⟩
  have hf_2n : Fits w (2 * inst.n) := fits_addr_of_le_2n hw (Nat.le_add_right _ 2)
  have htail : ∃ y, ExecWithin w phase2PrepTail x₁ y 2 ∧ CtxInv inst y ∧ y.mem = x₁.mem ∧
      y.regs rN = inst.n ∧ y.regs rTwoN = 2 * inst.n := by
    wram_exec (disch := first | assumption | exact Nat.le_refl _)
      [phase2PrepTail, hx₁_c.hrNOrig, (Nat.two_mul inst.n).symm, hf_2n]
    exact ⟨by ctxPreserve, rfl, by wram_simp, by wram_simp⟩
  obtain ⟨y, hy_ex, hy_c, hy_mem, hy_n, hy_2n⟩ := htail
  refine ⟨y, (hx₁_ex.seq hy_ex).mono ?_, hy_c, hy_n, hy_2n,
    ⟨fun u v => hy_mem ▸ (hx₁_done u v (Or.inl u.isLt)).2.1,
     fun u v => hy_mem ▸ (hx₁_done u v (Or.inl u.isLt)).2.2,
     fun u v => hy_mem ▸ (hx₁_done u v (Or.inl u.isLt)).1⟩⟩
  rw [Nat.mul_add, Nat.mul_comm inst.n (24 + 2), Nat.mul_left_comm, ← Nat.mul_assoc,
    Nat.mul_comm inst.n 6, Nat.add_assoc]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_ble_eq_true rfl)) _)
    (Nat.le_of_ble_eq_true rfl)

end Phase2Prep

end Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal
