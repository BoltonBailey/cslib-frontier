/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Multiword.Exact.AddSub
public import CslibFrontier.Computability.WordRAM.Multiword.Exact.CmpBitwise
public import CslibFrontier.Computability.WordRAM.Multiword.Exact.Mul
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Knuth Algorithm D single-digit step and quotient loop over the exact basis

Trial-quotient computation, guarded two-decrement adjustment, single quotient-digit step, and
unrolled high-to-low division loop for normalized multiword division.

## Main definitions

* `Cslib.WordRAM.Multiword.Exact.trialQuotCode`, `divAdjustCode`, `divDigitStepCode`,
  `divLoopCode`: normalized long-division step and unrolled loop builders.

## Main results

* `norm_scale_bounds`, `value_split_top1`, `isRegOnly_divLoopCode`, `exec_divLoop`.
-/

public section

namespace Cslib.WordRAM.Multiword.Exact

open Workspace
open scoped Schoolbook

section DivStep

variable {r : ℕ}

/-! ### Scaled multiword long division -/

theorem norm_scale_bounds {w vTop : ℕ} (hw : 2 ≤ w) (hv_pos : 1 ≤ vTop)
    (hv_lt : vTop < radix w) :
    let s := radix w / (vTop + 1)
    1 ≤ s ∧ s < radix w ∧ s * (vTop + 1) ≤ radix w ∧ radix w ≤ 2 * (s * vTop) := by
  intro s
  have hβ : 2 ≤ radix w := one_lt_radix hw
  have heven : 2 ∣ radix w := dvd_pow_self 2 (by omega)
  have hs_pos : 1 ≤ s := Nat.div_pos hv_lt (by omega)
  have hs_le : s * (vTop + 1) ≤ radix w := Nat.div_mul_le_self _ _
  have hs_lt : s < radix w := by nlinarith
  have htop : radix w < (s + 1) * (vTop + 1) := by
    have := Nat.lt_div_mul_add (a := radix w) (show 0 < vTop + 1 by omega)
    dsimp only [s]
    linarith
  refine ⟨hs_pos, hs_lt, hs_le, ?_⟩
  rcases eq_or_lt_of_le hs_pos with hs1 | hs2
  · obtain ⟨t, ht⟩ := heven
    rw [← hs1] at htop ⊢
    omega
  · rcases eq_or_lt_of_le hv_pos with hv1 | hv2
    · obtain ⟨t, ht⟩ := heven
      have : s = t := by
        dsimp only [s]
        rw [ht, ← hv1]
        omega
      nlinarith
    · nlinarith

private theorem trial_quot_bounds {β k U V wHi wMid vHi : ℕ} (hβ : 2 ≤ β)
    (hv_norm : β ≤ 2 * vHi) (hU_lt : U < β * V)
    (hU_lo : (wHi * β + wMid) * β ^ (k - 1) ≤ U)
    (hU_hi : U < (wHi * β + wMid + 1) * β ^ (k - 1))
    (hV_lo : vHi * β ^ (k - 1) ≤ V)
    (hV_hi : V < (vHi + 1) * β ^ (k - 1)) :
    let qStar := U / V
    let qHat := min (β - 1) ((wHi * β + wMid) / vHi)
    qStar < β ∧ qStar ≤ qHat ∧ qHat ≤ qStar + 2 := by
  intro qStar qHat
  have hv_pos : 0 < vHi := by omega
  have hpow_pos : 0 < β ^ (k - 1) := Nat.pow_pos (by omega)
  have hV_pos : 0 < V := lt_of_lt_of_le (Nat.mul_pos hv_pos hpow_pos) hV_lo
  have hq_lt : qStar < β := (Nat.div_lt_iff_lt_mul hV_pos).mpr (by linarith)
  have hq_le_div : qStar ≤ (wHi * β + wMid) / vHi := by
    refine (Nat.le_div_iff_mul_le hv_pos).mpr ?_
    have hmul : qStar * V ≤ U := Nat.div_mul_le_self U V
    have h1 : qStar * vHi * β ^ (k - 1) < (wHi * β + wMid + 1) * β ^ (k - 1) := by nlinarith
    have h2 : qStar * vHi < wHi * β + wMid + 1 := Nat.lt_of_mul_lt_mul_right h1
    omega
  have hq_le : qStar ≤ qHat := le_min (by omega) hq_le_div
  have hq_upper : qHat ≤ qStar + 2 := by
    by_contra hgt
    have hq_ge : qStar + 3 ≤ qHat := by omega
    have hq_le_b : qHat ≤ β - 1 := min_le_left _ _
    have hq_mul : qHat * vHi ≤ wHi * β + wMid :=
      (Nat.le_div_iff_mul_le hv_pos).mp (min_le_right _ _)
    have hrem : U < (qStar + 1) * V := by
      have := Nat.lt_div_mul_add (a := U) hV_pos
      dsimp only [qStar]
      linarith
    have hstep1 : (qStar + 1) * V < (qHat - 2) * (vHi + 1) * β ^ (k - 1) := by
      have ha : (qStar + 1) * V < (qStar + 1) * ((vHi + 1) * β ^ (k - 1)) :=
        Nat.mul_lt_mul_of_pos_left hV_hi (Nat.succ_pos qStar)
      have hle_q : qStar + 1 ≤ qHat - 2 := Nat.le_sub_of_add_le hq_ge
      have hb : (qStar + 1) * ((vHi + 1) * β ^ (k - 1)) ≤ (qHat - 2) * ((vHi + 1) * β ^ (k - 1)) :=
        Nat.mul_le_mul_right ((vHi + 1) * β ^ (k - 1)) hle_q
      linarith
    have hstep2 : (qHat - 2) * (vHi + 1) ≤ qHat * vHi := by
      have h2 : 2 ≤ qHat := by
        have : 3 ≤ qHat := Nat.le_trans (Nat.le_add_left 3 qStar) hq_ge
        exact Nat.le_of_succ_le this
      have hcancel : qHat - 2 + 2 = qHat := Nat.sub_add_cancel h2
      have hle_sub : qHat + 1 ≤ β :=
        Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hq_le_b (Nat.sub_lt (by omega) Nat.one_pos))
      nlinarith
    have hstep3 : (qHat - 2) * (vHi + 1) * β ^ (k - 1) ≤ U :=
      (Nat.mul_le_mul_right (β ^ (k - 1)) (hstep2.trans hq_mul)).trans hU_lo
    exact not_lt_of_ge hstep3 (hrem.trans hstep1)
  exact ⟨hq_lt, hq_le, hq_upper⟩

/-- Compute the clamped two-limb trial quotient `min ((wHi * β + wMid) / vHi) (β - 1)`. -/
@[expose] def trialQuotCode (wMid wHi vHi qHat oneR : Fin (r + 4)) : Code .exact (r + 4) :=
  ram_exact[
    total ← wHi * base;
    total ← total + wMid;
    qHat ← total / vHi;
    if qHat < base then [ total ← total ] else [ qHat ← base - oneR ] ]

/-- Decrement `qHat` if `qHat * v'` exceeds the current dividend window `win`. -/
@[expose] def divAdjustCode (win v' prodLo : List (Fin (r + 4)))
    (prodHi qHat flag oneR : Fin (r + 4)) : Code .exact (r + 4) :=
  .seq (cmpLtCode win (prodLo ++ [prodHi]) flag)
    (.branch (.eq flag oneR)
      (.seq (.op (.exactBin .sub qHat qHat oneR)) (mulScalarCode qHat v' prodLo prodHi))
      .skip)

/-- Execute one Knuth Algorithm D quotient-digit step with at most two decrements. -/
@[expose] def divDigitStepCode (win v' prodLo : List (Fin (r + 4)))
    (prodHi wMid wHi vHi qDst qHat flag oneR : Fin (r + 4)) : Code .exact (r + 4) :=
  let adj := divAdjustCode win v' prodLo prodHi qHat flag oneR
  .seq (trialQuotCode wMid wHi vHi qHat oneR)
    (.seq (mulScalarCode qHat v' prodLo prodHi)
      (.seq adj
        (.seq adj
          (.seq (.op (.copy zero oneR))
            (.seq (.op (.const carry 0))
              (.seq (subDigits win (prodLo ++ [prodHi]) win)
                (.op (.copy qDst qHat))))))))

private theorem isRegOnly_divDigitStepCode (win v' prodLo : List (Fin (r + 4)))
    (prodHi wMid wHi vHi qDst qHat flag oneR : Fin (r + 4)) :
    IsRegOnlyCode (divDigitStepCode win v' prodLo prodHi wMid wHi vHi qDst qHat flag oneR) := by
  have hadj : IsRegOnlyCode (divAdjustCode win v' prodLo prodHi qHat flag oneR) :=
    ⟨⟨trivial, isRegOnly_ltAux _ _ _⟩, ⟨trivial, isRegOnly_mulScalarCode _ _ _ _⟩, trivial⟩
  exact ⟨by simp [trialQuotCode, IsRegOnlyCode, IsRegOnlyOp, Op.exactBin],
    isRegOnly_mulScalarCode _ _ _ _,
    hadj, hadj, trivial, trivial, isRegOnly_subDigits _ _ _, trivial⟩

/-- Bundled disjointness constraints shared across `divAdjustCode` and `divDigitStepCode`. -/
private structure DivStepLayout (r k : ℕ) where
  win : List (Fin (r + 4))
  v' : List (Fin (r + 4))
  prodLo : List (Fin (r + 4))
  prodHi : Fin (r + 4)
  qHat : Fin (r + 4)
  flag : Fin (r + 4)
  oneR : Fin (r + 4)
  hwin_len : win.length = k + 1
  hv_len : v'.length = k
  hp_len : prodLo.length = k
  hall_digit : ∀ i ∈ win ++ v' ++ (prodLo ++ [prodHi]) ++ [qHat, flag, oneR], IsDigit i
  hall_nodup : (win ++ v' ++ (prodLo ++ [prodHi]) ++ [qHat, flag, oneR]).Nodup

private structure DivStepDisj {r k : ℕ} (L : DivStepLayout r k) : Prop where
  win_nodup : L.win.Nodup
  prod_nodup : (L.prodLo ++ [L.prodHi]).Nodup
  disj_pv : List.Disjoint (L.prodLo ++ [L.prodHi]) L.v'
  disj_wp : List.Disjoint L.win (L.prodLo ++ [L.prodHi])
  qHat_not_prod : L.qHat ∉ L.prodLo ++ [L.prodHi]
  qHat_not_win : L.qHat ∉ L.win
  qHat_not_v : L.qHat ∉ L.v'
  flag_not_v : L.flag ∉ L.v'
  flag_not_wp : L.flag ∉ L.win ++ (L.prodLo ++ [L.prodHi])
  oneR_not_wp : L.oneR ∉ L.win ++ (L.prodLo ++ [L.prodHi])
  qHat_ne_flag : L.qHat ≠ L.flag
  qHat_ne_oneR : L.qHat ≠ L.oneR
  flag_ne_oneR : L.flag ≠ L.oneR

private theorem DivStepLayout.written_disj {k : ℕ} (L : DivStepLayout r k) : DivStepDisj L := by
  have hnd := L.hall_nodup
  simp only [List.nodup_append, List.nodup_cons, List.nodup_nil, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, not_or, and_true] at hnd
  exact
    { win_nodup := hnd.1.1.1
      prod_nodup := (List.nodup_append.mp (List.nodup_append.mp L.hall_nodup).1).2.1
      disj_pv := fun _ _ _ => by grind
      disj_wp := fun _ _ _ => by grind
      qHat_not_prod := by grind
      qHat_not_win := by grind
      qHat_not_v := by grind
      flag_not_v := by grind
      flag_not_wp := by grind
      oneR_not_wp := by grind
      qHat_ne_flag := hnd.2.1.1.1
      qHat_ne_oneR := hnd.2.1.1.2
      flag_ne_oneR := hnd.2.1.2.1 }

private theorem exec_divAdjust {w k : ℕ} (hw : 2 ≤ w) (L : DivStepLayout r k) (x : Data (r + 4))
    (hbase : x.regs base = radix w) (hone : x.regs L.oneR = 1)
    (hwin : Bounded (radix w) x L.win) (hv : Bounded (radix w) x L.v')
    (hprod : Bounded (radix w) x (L.prodLo ++ [L.prodHi]))
    (hq_lt : x.regs L.qHat < radix w)
    (hpeq : value (radix w) x (L.prodLo ++ [L.prodHi]) = x.regs L.qHat * value (radix w) x L.v') :
    let q' := if value (radix w) x L.win < x.regs L.qHat * value (radix w) x L.v'
      then x.regs L.qHat - 1 else x.regs L.qHat
    ∃ y, ExecWithin w (divAdjustCode L.win L.v' L.prodLo L.prodHi L.qHat L.flag L.oneR) x y
        (10 * k + 9) ∧
      y.regs L.qHat = q' ∧ y.regs L.qHat < radix w ∧
      Bounded (radix w) y (L.prodLo ++ [L.prodHi]) ∧
      value (radix w) y (L.prodLo ++ [L.prodHi]) = q' * value (radix w) x L.v' ∧
      Frame x y (L.qHat :: L.flag :: (L.prodLo ++ [L.prodHi])) := by
  intro q'
  set prod := L.prodLo ++ [L.prodHi]
  have hd := L.written_disj
  have hlen_p : prod.length = k + 1 := by simp [prod, L.hp_len]
  have hdig : ∀ i ∈ L.win ++ L.v' ++ prod ++ [L.qHat, L.flag, L.oneR], IsDigit i := L.hall_digit
  obtain ⟨u, hu, _, huiff, hum, huf⟩ := exec_cmpLtCode (w := w) L.win prod L.flag
    (by rw [L.hwin_len, hlen_p]) hd.flag_not_wp x hwin hprod
  have hfu : Frame x u [L.flag] := ⟨hum, fun i hi _ _ => huf i (by simpa using hi)⟩
  rw [hpeq] at huiff
  by_cases hlt : value (radix w) x L.win < x.regs L.qHat * value (radix w) x L.v'
  · have hq_pos : 1 ≤ x.regs L.qHat := by
      by_contra h0
      simp [show x.regs L.qHat = 0 by omega] at hlt
    have hu_flag : u.regs L.flag = 1 := huiff.mpr hlt
    have hu_one : u.regs L.oneR = 1 := (huf L.oneR hd.flag_ne_oneR.symm).trans hone
    have hu_q : u.regs L.qHat = x.regs L.qHat := huf L.qHat hd.qHat_ne_flag
    have hq_sub_fit : Fits w (x.regs L.qHat - 1) :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hq_lt.trans (radix_fits hw))
    let u₁ := u.set L.qHat (x.regs L.qHat - 1)
    have hdec : ExecWithin w (.op (.exactBin .sub L.qHat L.qHat L.oneR)) u u₁ 1 := by
      wram_exec [hu_q, hu_one, hq_pos, hq_sub_fit]
    have hfu₁ : Frame u u₁ [L.qHat] := frame_set_mem u _
    have hv_u₁ : ∀ i ∈ L.v', u₁.regs i = x.regs i := fun i hi => by
      have : i ≠ L.qHat := fun h => hd.qHat_not_v (h ▸ hi)
      have : i ≠ L.flag := fun h => hd.flag_not_v (h ▸ hi)
      have := huf i (by assumption)
      grind
    have hq_d : IsDigit L.qHat := hdig L.qHat (by simp)
    have hf_d : IsDigit L.flag := hdig L.flag (by simp)
    obtain ⟨y, hy, hyb, hyv, hyf⟩ := exec_mulScalarCode (w := w) L.qHat L.v' L.prodLo L.prodHi
      (L.hv_len.trans L.hp_len.symm) hq_d (fun i hi => hdig i (by simp [hi]))
      (fun i hi => hdig i (by grind)) hd.prod_nodup hd.qHat_not_prod hd.disj_pv u₁
      (by grind) (by grind) (fun i hi => hv_u₁ i hi ▸ hv i hi)
    have hyq : y.regs L.qHat = x.regs L.qHat - 1 :=
      (hyf.digit_regs hq_d hd.qHat_not_prod).trans (by grind)
    rw [value_congr hv_u₁] at hyv
    refine ⟨y,
      (hu.seq (ExecWithin.branch_pos (by simp [hu_flag, hu_one]) (hdec.seq hy))).mono ?_,
      by simpa [q', hlt] using hyq, by omega, hyb, by simpa [q', hlt, u₁] using hyv,
      frame_trans (frame_mono hfu (by simp))
        (frame_trans (frame_mono hfu₁ (by simp))
          (frame_mono hyf fun _ h => by simp [prod, h]))⟩
    rw [L.hwin_len, L.hp_len]
    omega
  · have hu_flag : u.regs L.flag ≠ 1 := mt huiff.mp hlt
    have hu_one : u.regs L.oneR = 1 := (huf L.oneR hd.flag_ne_oneR.symm).trans hone
    have hu_prod : ∀ i ∈ prod, u.regs i = x.regs i := fun i hi =>
      huf i fun h => hd.flag_not_wp (List.mem_append_right _ (h ▸ hi))
    refine ⟨u,
      (hu.seq (ExecWithin.branch_neg (by simp [hu_flag, hu_one])
        (Cslib.Program.ExecWithin.skip (T := 0)))).mono ?_,
      by simp [q', hlt, huf L.qHat hd.qHat_ne_flag],
      huf L.qHat hd.qHat_ne_flag ▸ hq_lt,
      fun i hi => hu_prod i hi ▸ hprod i hi, ?_, frame_mono hfu (by simp)⟩
    · rw [L.hwin_len]
      omega
    · rw [value_congr hu_prod, hpeq]
      simp [q', hlt]

private theorem value_split_top2 {β k : ℕ} (hk : 2 ≤ k) {x : Data (r + 4)}
    {win : List (Fin (r + 4))} (hlen : win.length = k + 1) (hb : Bounded β x win) :
    let wHi := x.regs win[k]
    let wMid := x.regs win[k - 1]
    (wHi * β + wMid) * β ^ (k - 1) ≤ value β x win ∧
      value β x win < (wHi * β + wMid + 1) * β ^ (k - 1) := by
  intro wHi wMid
  have h1 : win.take (k - 1) ++ [win[k - 1], win[k]] = win := by
    rw [← List.singleton_append, ← List.append_assoc,
      ← List.take_succ_eq_append_getElem (by omega), show k - 1 + 1 = k by omega]
    exact take_append_getElem_eq_self hlen
  have hlo : value β x (win.take (k - 1)) < β ^ (k - 1) := by
    have := value_lt_pow (bounded_mono hb (List.take_subset (k - 1) win))
    rwa [List.length_take_of_le (by omega)] at this
  have hval : value β x win = value β x (win.take (k - 1)) + (wHi * β + wMid) * β ^ (k - 1) := by
    conv_lhs => rw [← h1]
    rw [value_append, List.length_take_of_le (by omega), value_cons, value_singleton]
    ring
  rw [hval]
  constructor
  · exact Nat.le_add_left _ _
  · linarith

/-- Decompose a `k`-limb value (`1 ≤ k`) into its `(k - 1)` low limbs and top limb. -/
theorem value_split_top1 {β k : ℕ} (hk : 1 ≤ k) {x : Data (r + 4)}
    {vs : List (Fin (r + 4))} (hlen : vs.length = k) (hb : Bounded β x vs) :
    x.regs vs[k - 1] * β ^ (k - 1) ≤ value β x vs ∧
      value β x vs < (x.regs vs[k - 1] + 1) * β ^ (k - 1) := by
  have h1 : vs.take (k - 1) ++ [vs[k - 1]] = vs := take_append_getElem_eq_self (by omega)
  have hlo : value β x (vs.take (k - 1)) < β ^ (k - 1) := by
    have := value_lt_pow (bounded_mono hb (List.take_subset (k - 1) vs))
    rwa [List.length_take_of_le (by omega)] at this
  have hval : value β x vs = value β x (vs.take (k - 1)) + x.regs vs[k - 1] * β ^ (k - 1) := by
    conv_lhs => rw [← h1]
    rw [value_append, List.length_take_of_le (by omega), value_singleton, Nat.mul_comm]
  rw [hval, Nat.add_mul, one_mul]
  exact ⟨Nat.le_add_left _ _, by linarith⟩

private theorem exec_trialQuot {w k : ℕ} (hw : 2 ≤ w) (hk : 2 ≤ k) (L : DivStepLayout r k)
    (x : Data (r + 4)) (hbase : x.regs base = radix w) (hone : x.regs L.oneR = 1)
    (hwin : Bounded (radix w) x L.win)
    (hv_norm : radix w ≤ 2 * x.regs (L.v'[k - 1]'(L.hv_len.symm ▸ by omega))) :
    let wHi := L.win[k]'(L.hwin_len.symm ▸ by omega)
    let wMid := L.win[k - 1]'(L.hwin_len.symm ▸ by omega)
    let vHi := L.v'[k - 1]'(L.hv_len.symm ▸ by omega)
    let qHat0 := min (radix w - 1) ((x.regs wHi * radix w + x.regs wMid) / x.regs vHi)
    ∃ y, ExecWithin w (trialQuotCode wMid wHi vHi L.qHat L.oneR) x y 6 ∧
      y.regs L.qHat = qHat0 ∧ Frame x y [L.qHat] := by
  intro wHi wMid vHi qHat0
  have hβ : 2 ≤ radix w := one_lt_radix hw
  have hwhi : x.regs wHi < radix w := hwin wHi (List.getElem_mem _)
  have hwmid : x.regs wMid < radix w := hwin wMid (List.getElem_mem _)
  have hvpos : 0 < x.regs vHi := by
    dsimp only [vHi]
    omega
  have hnum_lt : x.regs wHi * radix w + x.regs wMid < radix w ^ 2 := by nlinarith
  have hnum_fit : Fits w (x.regs wHi * radix w + x.regs wMid) := hnum_lt.trans_le (radix_sq_le w)
  have hmul_fit : Fits w (x.regs wHi * radix w) := by fits
  set t := (x.regs wHi * radix w + x.regs wMid) / x.regs vHi
  have ht_fit : Fits w t := hnum_fit.of_le (Nat.div_le_self _ _)
  have hhi_t : wHi ≠ total := (digit_ne (L.hall_digit wHi (by simp [wHi]))).1
  have hmid_t : wMid ≠ total := (digit_ne (L.hall_digit wMid (by simp [wMid]))).1
  have hv_t : vHi ≠ total := (digit_ne (L.hall_digit vHi (by simp [vHi]))).1
  have hq_d : IsDigit L.qHat := L.hall_digit L.qHat (by simp)
  have hqo : L.oneR ≠ L.qHat := L.written_disj.qHat_ne_oneR.symm
  have hpred := fits_pred_radix hw
  by_cases hlt : t < radix w
  · wram_exec [trialQuotCode, hbase, hmul_fit, hnum_fit, ht_fit, hvpos.ne', hhi_t, hmid_t, hv_t,
      hlt, (digit_ne hq_d).2.2.1.symm]
    refine ⟨?_, rfl, fun i hi _ _ => ?_⟩
    · wram_simp [t]
      exact (Nat.min_eq_right (Nat.le_sub_one_of_lt hlt)).symm
    · simp only [List.mem_singleton] at hi
      wram_simp
  · have hb_one : 1 ≤ radix w := by omega
    wram_exec [trialQuotCode, hbase, hone, hmul_fit, hnum_fit, ht_fit, hvpos.ne', hhi_t, hmid_t,
      hv_t, hlt, hb_one, hpred, (digit_ne hq_d).2.2.1.symm, hqo,
      (digit_ne (L.hall_digit L.oneR (by simp))).1]
    · refine ⟨?_, rfl, fun i hi _ _ => ?_⟩
      · simp only [Data.set_regs, Function.update_self,
          Function.update_of_ne (digit_ne (L.hall_digit L.oneR (by simp))).1, hone]
        exact (Nat.min_eq_left (Nat.le_trans (Nat.sub_le _ _) (Nat.not_lt.mp hlt))).symm
      · simp only [List.mem_singleton] at hi
        wram_simp
    · rw [Data.set_regs, Function.update_of_ne (digit_ne (L.hall_digit L.oneR (by simp))).1,
        Data.set_regs, Function.update_of_ne (digit_ne (L.hall_digit L.oneR (by simp))).1, hone]
      exact hb_one

private theorem two_adjust_eq_div {U V q0 : ℕ} (hV : 0 < V)
    (hlo : U / V ≤ q0) (hhi : q0 ≤ U / V + 2) :
    let step (q : ℕ) := if U < q * V then q - 1 else q
    step (step q0) = U / V := by
  intro step
  have hle : U / V * V ≤ U := Nat.div_mul_le_self U V
  have hgt : U < (U / V + 1) * V := by
    have := Nat.lt_div_mul_add (a := U) hV
    linarith
  have hcases : q0 = U / V ∨ q0 = U / V + 1 ∨ q0 = U / V + 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · simp [step, not_lt.mpr hle]
  · simp [step, hgt, not_lt.mpr hle]
  · have hgt2 : U < (U / V + 2) * V := by nlinarith
    simp [step, hgt2, hgt]

private theorem DivStepLayout.frame_keep {w k : ℕ} (L : DivStepLayout r k)
    {x s : Data (r + 4)} (hf : Frame x s (L.qHat :: L.flag :: (L.prodLo ++ [L.prodHi])))
    (hbase : x.regs base = radix w) (hone : x.regs L.oneR = 1)
    (hwin : Bounded (radix w) x L.win) (hv : Bounded (radix w) x L.v') :
    s.regs base = radix w ∧ s.regs L.oneR = 1 ∧
      Bounded (radix w) s L.win ∧ Bounded (radix w) s L.v' ∧
      value (radix w) s L.win = value (radix w) x L.win ∧
      value (radix w) s L.v' = value (radix w) x L.v' := by
  have hd := L.written_disj
  have hdig := L.hall_digit
  have hsw : ∀ i ∈ L.win, s.regs i = x.regs i := fun i hi => by
    have := hdig i (by simp [hi])
    have : i ∉ L.qHat :: L.flag :: (L.prodLo ++ [L.prodHi]) := by
      simp only [List.mem_cons, not_or]
      exact ⟨fun h => hd.qHat_not_win (h ▸ hi), fun h => hd.flag_not_wp (by simp [← h, hi]),
        fun h => hd.disj_wp hi h⟩
    grind
  have hsv : ∀ i ∈ L.v', s.regs i = x.regs i := fun i hi => by
    have := hdig i (by simp [hi])
    have : i ∉ L.qHat :: L.flag :: (L.prodLo ++ [L.prodHi]) := by
      simp only [List.mem_cons, not_or]
      exact ⟨fun h => hd.qHat_not_v (h ▸ hi), fun h => hd.flag_not_v (h ▸ hi),
        fun h => hd.disj_pv h hi⟩
    grind
  have hsb : s.regs base = radix w :=
    (hf.base_regs fun i hi =>
      hdig i (by simp only [List.mem_append, List.mem_cons] at hi ⊢; tauto)).trans hbase
  have hso : s.regs L.oneR = 1 := by
    have := hdig L.oneR (by simp)
    have : L.oneR ∉ L.qHat :: L.flag :: (L.prodLo ++ [L.prodHi]) := by
      simp only [List.mem_cons, not_or]
      exact ⟨hd.qHat_ne_oneR.symm, hd.flag_ne_oneR.symm,
        fun h => hd.oneR_not_wp (List.mem_append_right _ h)⟩
    grind
  exact ⟨hsb, hso, fun i hi => hsw i hi ▸ hwin i hi, fun i hi => hsv i hi ▸ hv i hi,
    value_congr hsw, value_congr hsv⟩

private theorem top_limb_zero_of_lt {β k : ℕ} {ds : List (Fin (r + 4))} {x : Data (r + 4)}
    (hlen : ds.length = k + 1) (hb : Bounded β x ds) (hlt : value β x ds < β ^ k) :
    x.regs (ds[k]'(by omega)) = 0 := by
  by_contra hne
  have hsp := value_split_top1 (by omega : 1 ≤ k + 1) hlen hb
  have hge : β ^ k ≤ value β x ds := by
    simpa using (Nat.le_mul_of_pos_left (β ^ k) (Nat.pos_of_ne_zero hne)).trans hsp.1
  omega

private theorem exec_divDigitStep {w k : ℕ} (hw : 2 ≤ w) (hk : 2 ≤ k) (L : DivStepLayout r k)
    (qDst : Fin (r + 4)) (hqd_d : IsDigit qDst)
    (hqd_not : qDst ∉ L.win ++ L.v' ++ (L.prodLo ++ [L.prodHi]) ++ [L.qHat, L.flag, L.oneR])
    (x : Data (r + 4)) (hbase : x.regs base = radix w) (hone : x.regs L.oneR = 1)
    (hwin : Bounded (radix w) x L.win) (hv : Bounded (radix w) x L.v')
    (hv_norm : radix w ≤ 2 * x.regs (L.v'[k - 1]'(L.hv_len.symm ▸ by omega)))
    (hU_lt : value (radix w) x L.win < radix w * value (radix w) x L.v') :
    let wHi := L.win[k]'(L.hwin_len.symm ▸ by omega)
    let wMid := L.win[k - 1]'(L.hwin_len.symm ▸ by omega)
    let vHi := L.v'[k - 1]'(L.hv_len.symm ▸ by omega)
    ∃ y, ExecWithin w
        (divDigitStepCode L.win L.v' L.prodLo L.prodHi wMid wHi vHi qDst L.qHat L.flag L.oneR)
        x y (32 * k + 35) ∧
      Bounded (radix w) y L.win ∧ y.regs qDst < radix w ∧
      y.regs qDst = value (radix w) x L.win / value (radix w) x L.v' ∧
      value (radix w) y (L.win.take k) = value (radix w) x L.win % value (radix w) x L.v' ∧
      y.regs base = radix w ∧ y.mem = x.mem ∧
      ∀ i, IsDigit i → i ∉ qDst :: L.qHat :: L.flag :: (L.win ++ (L.prodLo ++ [L.prodHi])) →
        y.regs i = x.regs i := by
  intro wHi wMid vHi
  set U := value (radix w) x L.win
  set V := value (radix w) x L.v'
  set prod := L.prodLo ++ [L.prodHi]
  have hβ : 2 ≤ radix w := one_lt_radix hw
  have hd := L.written_disj
  have hU2 := value_split_top2 hk L.hwin_len hwin
  have hV1 := value_split_top1 (by omega) L.hv_len hv
  obtain ⟨hq_lt, hq_le, hq_up⟩ := trial_quot_bounds hβ hv_norm hU_lt hU2.1 hU2.2 hV1.1 hV1.2
  have hV_pos : 0 < V := lt_of_lt_of_le (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) hV1.1
  have hdig := L.hall_digit
  have hw_d : ∀ i ∈ L.win, IsDigit i := fun i hi => hdig i (by simp [hi])
  have hv_d : ∀ i ∈ L.v', IsDigit i := fun i hi => hdig i (by simp [hi])
  have hp_d : ∀ i ∈ prod, IsDigit i := fun i hi =>
    hdig i (List.mem_append_left _ (List.mem_append_right _ hi))
  have hq_d : IsDigit L.qHat := hdig L.qHat (by simp)
  have adjStep {s : Data (r + 4)} (hfs : Frame x s (L.qHat :: L.flag :: prod))
      (hsp : Bounded (radix w) s prod) (hsq : s.regs L.qHat < radix w)
      (hspeq : value (radix w) s prod = s.regs L.qHat * V) :
      let q' := if U < s.regs L.qHat * V then s.regs L.qHat - 1 else s.regs L.qHat
      ∃ s', ExecWithin w (divAdjustCode L.win L.v' L.prodLo L.prodHi L.qHat L.flag L.oneR) s s'
          (10 * k + 9) ∧
        s'.regs L.qHat = q' ∧ s'.regs L.qHat < radix w ∧ Bounded (radix w) s' prod ∧
        value (radix w) s' prod = q' * V ∧ Frame x s' (L.qHat :: L.flag :: prod) := by
    obtain ⟨sb, so, sw, sv, su, svv⟩ := L.frame_keep hfs hbase hone hwin hv
    obtain ⟨s', hs', hq', hqlt', hp', hpeq', hf'⟩ :=
      exec_divAdjust hw L s sb so sw sv hsp hsq (by rwa [svv])
    exact ⟨s', hs', by rwa [su, svv] at hq', hqlt', hp', by rwa [su, svv] at hpeq',
      frame_trans hfs hf'⟩
  refine WP.exists_execWithin ?_
  dsimp only [divDigitStepCode]
  wram_call (exec_trialQuot hw hk L x hbase hone hwin hv_norm) with s₁ ⟨hs₁q, hf₁⟩
  have hq0_lt : s₁.regs L.qHat < radix w := hs₁q ▸ (min_le_left _ _).trans_lt (by omega)
  have hs₁_v : ∀ i ∈ L.v', s₁.regs i = x.regs i := fun i hi =>
    hf₁.digit_regs (hv_d i hi) (by grind [hd.qHat_not_v])
  wram_call (exec_mulScalarCode (w := w) L.qHat L.v' L.prodLo L.prodHi
    (L.hv_len.trans L.hp_len.symm) hq_d hv_d hp_d hd.prod_nodup hd.qHat_not_prod hd.disj_pv s₁
    ((hf₁.base_regs (by simp [hq_d])).trans hbase) hq0_lt
    (fun i hi => hs₁_v i hi ▸ hv i hi)) with s₂ ⟨hs₂p, hs₂peq, hf₂⟩
  have hf₁₂ : Frame x s₂ (L.qHat :: L.flag :: prod) :=
    frame_trans (frame_mono hf₁ (by simp))
      (frame_mono hf₂ fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have hs₂q : s₂.regs L.qHat = s₁.regs L.qHat := hf₂.digit_regs hq_d hd.qHat_not_prod
  wram_call (adjStep hf₁₂ hs₂p (hs₂q ▸ hq0_lt) (by rwa [value_congr hs₁_v, ← hs₂q] at hs₂peq)) with
    s₃ ⟨hs₃q, hs₃qlt, hs₃p, hs₃peq, hf₁₃⟩
  wram_call (adjStep hf₁₃ hs₃p hs₃qlt (hs₃q ▸ hs₃peq)) with
    s₄ ⟨hs₄q, _, hs₄p, hs₄peq, hf₁₄⟩
  obtain ⟨sb4, so4, sw4, _, su4, _⟩ := L.frame_keep hf₁₄ hbase hone hwin hv
  have hs₄_exact : s₄.regs L.qHat = U / V :=
    hs₄q.trans (hs₃q ▸ hs₂q ▸ hs₁q ▸ two_adjust_eq_div hV_pos hq_le hq_up)
  wram_exec
  refine WP.name fun s₅ hs₅ => ?_
  subst hs₅
  have hf₄₅ : Frame s₄ ((s₄.set zero (s₄.regs L.oneR)).set carry 0) [zero] :=
    frame_trans (frame_set_mem s₄ _) (frame_set_carry _ 0 _)
  have hs₅b : ((s₄.set zero (s₄.regs L.oneR)).set carry 0).regs base = radix w := by wram_simp [sb4]
  have hnz {i : Fin (r + 4)} (hi : IsDigit i) : i ∉ ([zero] : List (Fin (r + 4))) := fun hm =>
    (digit_ne hi).2.2.2 (List.mem_singleton.mp hm)
  wram_call (exec_subDigits hw L.win prod L.win rfl (by simp [prod, L.hp_len, L.hwin_len])
    hw_d hp_d hw_d hd.win_nodup hd.disj_wp (Or.inl rfl) _ hs₅b (by wram_simp [so4])
    (hf₄₅.bounded_of_digits hw_d (fun i hi => hnz (hw_d i hi)) sw4)
    (hf₄₅.bounded_of_digits hp_d (fun i hi => hnz (hp_d i hi)) hs₄p)
    (by wram_simp)) with s₆ ⟨hs₆w, hs₆c, hs₆eq, hf₆⟩
  rw [hf₄₅.value_eq_of_digits hw_d (fun i hi => hnz (hw_d i hi)),
    hf₄₅.value_eq_of_digits hp_d (fun i hi => hnz (hp_d i hi)), su4, hs₄peq, ← hs₄q, hs₄_exact,
    show ((s₄.set zero (s₄.regs L.oneR)).set carry 0).regs carry = 0 by wram_simp,
    add_zero] at hs₆eq
  have hb0 : s₆.regs carry = 0 :=
    (borrow_eq_zero_iff (value_lt_pow hs₆w) hs₆c hs₆eq).mpr (Nat.div_mul_le_self U V)
  have hrem_eq : value (radix w) s₆ L.win = U % V := by
    rw [hb0, zero_mul, add_zero] at hs₆eq
    linarith [Nat.mod_add_div U V]
  have hV_lt : V < radix w ^ k := by simpa [L.hv_len] using value_lt_pow hv
  have htop_zero : s₆.regs wHi = 0 :=
    top_limb_zero_of_lt L.hwin_len hs₆w (hrem_eq ▸ (Nat.mod_lt U hV_pos).trans hV_lt)
  wram_exec
  have hq_s₆ : s₆.regs L.qHat = U / V :=
    (hf₆.digit_regs hq_d hd.qHat_not_win).trans
      ((hf₄₅.digit_regs hq_d (by simp [(digit_ne hq_d).2.2.2])).trans hs₄_exact)
  have hyw : ∀ i ∈ L.win, (s₆.set qDst (s₆.regs L.qHat)).regs i = s₆.regs i := fun i hi =>
    Function.update_of_ne (by grind) _ _
  refine ⟨by linarith [L.hp_len, L.hwin_len], fun i hi => hyw i hi ▸ hs₆w i hi,
    by wram_simp [hq_s₆, hq_lt], by wram_simp [hq_s₆], ?_,
    by wram_simp [(digit_ne hqd_d).2.2.1.symm, (hf₆.base_regs hw_d).trans hs₅b],
    hf₆.1.trans (hf₄₅.1.trans hf₁₄.1), fun i hid hni => ?_⟩
  · rw [value_congr fun i hi => hyw i (List.mem_of_mem_take hi),
      value_take_eq_of_getLast_zero L.hwin_len htop_zero, hrem_eq]
  · exact (Function.update_of_ne (by grind) _ _).trans <|
      (hf₆.digit_regs hid (by grind)).trans <|
        (hf₄₅.digit_regs hid (hnz hid)).trans (hf₁₄.digit_regs hid (by grind))

/-- Unrolled high-to-low Knuth Algorithm D quotient-digit loop. -/
@[expose] def divLoopCode (v' prodLo : List (Fin (r + 4)))
    (prodHi vHi qHat flag oneR : Fin (r + 4)) (k : ℕ) :
    Nat → List (Fin (r + 4)) → List (Fin (r + 4)) → Code .exact (r + 4)
  | 0, _, _ => .skip
  | j + 1, uCur, qCur =>
    let win := uCur.drop j
    if h : k < win.length ∧ j < qCur.length then
      .seq (divDigitStepCode win v' prodLo prodHi win[k - 1] win[k] vHi qCur[j] qHat flag oneR)
        (divLoopCode v' prodLo prodHi vHi qHat flag oneR k j (uCur.take (j + k)) (qCur.take j))
    else
      .skip

/-- `divLoopCode` uses only register instructions. -/
theorem isRegOnly_divLoopCode (v' prodLo : List (Fin (r + 4)))
    (prodHi vHi qHat flag oneR : Fin (r + 4)) (k count : ℕ)
    (uCur qCur : List (Fin (r + 4))) :
    IsRegOnlyCode (divLoopCode v' prodLo prodHi vHi qHat flag oneR k count uCur qCur) := by
  induction count generalizing uCur qCur with
  | zero => trivial
  | succ j ih =>
    dsimp only [divLoopCode]
    split_ifs
    · exact ⟨isRegOnly_divDigitStepCode _ _ _ _ _ _ _ _ _ _ _, ih _ _⟩
    · trivial

private theorem divLoop_step_arith {β j lo win V rem qNext : ℕ}
    (hrec : rem + qNext * V = lo + β ^ j * (win % V)) :
    rem + (qNext + β ^ j * (win / V)) * V = lo + β ^ j * win := by
  have h1 : rem + (qNext + β ^ j * (win / V)) * V =
      (rem + qNext * V) + β ^ j * (win / V * V) := by ring
  have h2 : β ^ j * (win % V) + β ^ j * (win / V * V) = β ^ j * win := by
    rw [← Nat.mul_add, Nat.mul_comm _ V, Nat.mod_add_div]
  rw [h1, hrec]
  omega

/-- Execute `divLoopCode` over a normalized divisor with exact quotient, remainder, and framing. -/
theorem exec_divLoop {w k count : ℕ} (hw : 2 ≤ w) (hk : 2 ≤ k)
    (v' prodLo : List (Fin (r + 4))) (prodHi qHat flag oneR : Fin (r + 4))
    (uCur qCur : List (Fin (r + 4)))
    (hu_len : uCur.length = count + k) (hq_len : qCur.length = count)
    (hv_len : v'.length = k) (hp_len : prodLo.length = k)
    (hall_d : ∀ i ∈ uCur ++ qCur ++ v' ++ (prodLo ++ [prodHi]) ++ [qHat, flag, oneR], IsDigit i)
    (hall_nd : (uCur ++ qCur ++ v' ++ (prodLo ++ [prodHi]) ++ [qHat, flag, oneR]).Nodup)
    (x : Data (r + 4)) (hbase : x.regs base = radix w) (hone : x.regs oneR = 1)
    (hu : Bounded (radix w) x uCur) (hv : Bounded (radix w) x v')
    (hv_norm : radix w ≤ 2 * x.regs (v'[k - 1]'(by omega)))
    (htop_lt : value (radix w) x (uCur.drop count) < value (radix w) x v') :
    let vHi := v'[k - 1]'(by omega)
    ∃ y, ExecWithin w (divLoopCode v' prodLo prodHi vHi qHat flag oneR k count uCur qCur)
        x y (count * (32 * k + 35)) ∧
      Bounded (radix w) y (uCur.take k) ∧ Bounded (radix w) y qCur ∧
      value (radix w) y (uCur.take k) < value (radix w) x v' ∧
      value (radix w) y (uCur.take k) + value (radix w) y qCur * value (radix w) x v' =
        value (radix w) x uCur ∧
      y.regs base = radix w ∧ y.mem = x.mem ∧
      ∀ i, IsDigit i → i ∉ qHat :: flag :: (uCur ++ qCur ++ (prodLo ++ [prodHi])) →
        y.regs i = x.regs i := by
  intro vHi
  induction count generalizing uCur qCur x with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero hq_len
    have hu0_take : uCur.take k = uCur := List.take_of_length_le (by omega)
    exact ⟨x, Cslib.Program.ExecWithin.skip, bounded_mono hu (List.take_subset _ _),
      by simp [Bounded], by simpa [hu0_take] using htop_lt, by simp [hu0_take, value], hbase, rfl,
      fun _ _ _ => rfl⟩
  | succ j ih =>
    set win := uCur.drop j
    set prod := prodLo ++ [prodHi]
    set uNext := uCur.take (j + k)
    set qNext := qCur.take j
    set qTop := qCur[j]
    have hwin_len : win.length = k + 1 := List.length_drop.trans (by omega)
    have hsub_u : List.Sublist win uCur := List.drop_sublist j uCur
    have hq_split : qNext ++ [qTop] = qCur := take_append_getElem_eq_self hq_len
    have hunext_eq : uNext = uCur.take j ++ win.take k := List.take_add
    have hstep_sub := (((hsub_u.trans (List.sublist_append_left uCur qCur)).append_right
      v').append_right prod).append_right [qHat, flag, oneR]
    have hsub_next := ((((List.take_sublist (j + k) uCur).append
      (List.take_sublist j qCur)).append_right v').append_right prod).append_right
      [qHat, flag, oneR]
    have hnd_split := hall_nd
    rw [← List.take_append_drop j uCur, ← hq_split] at hnd_split
    simp only [List.nodup_append, List.nodup_cons, List.nodup_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, not_or, and_true] at hnd_split
    obtain ⟨⟨⟨⟨⟨_, _, h12⟩, ⟨_, _, h34⟩, h1234⟩, _, h5⟩, _, h6⟩, hctrl, h7⟩ := hnd_split
    have hdisj (a : Fin (r + 4)) :
        (a ∈ uCur.take j ∨ a ∈ qNext ∨ a ∈ v' ∨ a = oneR →
          a ∈ uCur ++ qCur ++ v' ++ prod ++ [qHat, flag, oneR] ∧
          a ∉ qTop :: qHat :: flag :: (win ++ prod)) ∧
        (a = qTop → a ∉ win ++ v' ++ prod ++ [qHat, flag, oneR] ∧
          a ∉ qHat :: flag :: (uNext ++ qNext ++ prod)) := by
      have ht₁ := List.mem_of_mem_take (l := uCur) (i := j) (a := a)
      have ht₂ : a ∈ qNext → a ∈ qCur := List.mem_of_mem_take
      have hnu : a ∈ uNext → a ∈ uCur.take j ∨ a ∈ win :=
        fun h => (List.mem_append.mp (hunext_eq ▸ h)).imp_right List.mem_of_mem_take
      clear ih hu hv hbase hone hall_d hall_nd hstep_sub hsub_next hq_split hunext_eq hsub_u
        hwin_len hv_norm htop_lt
      simp only [win, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnu ⊢
      grind
    have hqt_mem : qTop ∈ qCur := List.getElem_mem _
    have htlen : (uCur.take j).length = j := List.length_take_of_le (by omega)
    let L : DivStepLayout r k :=
      ⟨win, v', prodLo, prodHi, qHat, flag, oneR, hwin_len, hv_len, hp_len,
        fun i hi => hall_d i (hstep_sub.subset hi), hall_nd.sublist hstep_sub⟩
    have hβ := one_lt_radix hw
    have hU_lt : value (radix w) x win < radix w * value (radix w) x v' := by
      rw [show win = uCur[j] :: uCur.drop (j + 1) from List.drop_eq_getElem_cons (by omega),
        value_cons]
      nlinarith [hu uCur[j] (List.getElem_mem _)]
    have hV_pos : 0 < value (radix w) x v' :=
      lt_of_lt_of_le (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
        (value_split_top1 (by omega) hv_len hv).1
    refine WP.exists_execWithin ?_
    dsimp only [divLoopCode]
    rw [dite_eq_left_of_eq_true (eq_true ⟨hwin_len ▸ Nat.lt_succ_self k, by omega⟩)]
    wram_call (exec_divDigitStep hw hk L qTop (hall_d qTop (by simp [hqt_mem]))
      ((hdisj qTop).2 rfl).1 x hbase hone (bounded_mono hu hsub_u.subset) hv hv_norm hU_lt) with
      z ⟨hzw, hzq_lt, hzq_eq, hzrem, hzb, hzm, hzf⟩
    have hz_eq {i} (hi : i ∈ uCur.take j ∨ i ∈ qNext ∨ i ∈ v' ∨ i = oneR) : z.regs i = x.regs i :=
      hzf i (hall_d i ((hdisj i).1 hi).1) ((hdisj i).1 hi).2
    have hzv_val : value (radix w) z v' = value (radix w) x v' :=
      value_congr fun i hi => hz_eq (Or.inr (Or.inr (Or.inl hi)))
    have hdrop_next : uNext.drop j = win.take k := by simp [hunext_eq, htlen]
    wram_call (ih uNext qNext (List.length_take_of_le (by omega))
      (List.length_take_of_le (by omega)) (fun i hi => hall_d i (hsub_next.subset hi))
      (hall_nd.sublist hsub_next) z hzb ((hz_eq (Or.inr (Or.inr (Or.inr rfl)))).trans hone)
      (fun i hi => (List.mem_append.mp (by rwa [← hunext_eq])).elim
        (fun h => hz_eq (Or.inl h) ▸ hu i (List.mem_of_mem_take h))
        (fun h => hzw i (List.mem_of_mem_take h)))
      (fun i hi => hz_eq (Or.inr (Or.inr (Or.inl hi))) ▸ hv i hi)
      ((hz_eq (Or.inr (Or.inr (Or.inl (List.getElem_mem _))))).symm ▸ hv_norm)
      (by simpa only [hdrop_next, hzrem, hzv_val, L] using Nat.mod_lt _ hV_pos)) with
      y ⟨hyu, hyq, hyrem_lt, hyeq, hyb, hym, hyf⟩
    have hyqt : y.regs qTop = value (radix w) x win / value (radix w) x v' :=
      (hyf qTop (hall_d qTop (by simp [hqt_mem])) ((hdisj qTop).2 rfl).2).trans hzq_eq
    have ht_take : uNext.take k = uCur.take k := by simp [uNext, List.take_take]
    rw [ht_take, hzv_val] at hyrem_lt hyeq
    refine ⟨Nat.le_of_eq (by ring), ht_take ▸ hyu, fun i hi =>
        (List.mem_append.mp (by rwa [hq_split])).elim (hyq i) fun h =>
          (List.mem_singleton.mp h).symm ▸ hyqt.symm ▸ hzq_eq ▸ hzq_lt,
      hyrem_lt, ?_, hyb, hym.trans hzm, fun i hid hni => ?_⟩
    · have hu_split_x := congrArg (value (radix w) x) (List.take_append_drop j uCur).symm
      rw [value_append, htlen] at hu_split_x
      rw [hunext_eq, value_append, htlen, value_congr fun i hi => hz_eq (Or.inl hi), hzrem] at hyeq
      rw [← hq_split, value_append, value_singleton, List.length_take_of_le (by omega), hyqt,
        hu_split_x]
      exact divLoop_step_arith hyeq
    · simp only [List.mem_append, List.mem_cons, not_or] at hni
      refine (hyf i hid ?_).trans (hzf i hid ?_) <;>
        simp only [L, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
      · exact ⟨hni.1, hni.2.1, ⟨⟨mt List.mem_of_mem_take hni.2.2.1.1,
          mt List.mem_of_mem_take hni.2.2.1.2⟩, hni.2.2.2⟩⟩
      · exact ⟨fun h => hni.2.2.1.2 (h ▸ hqt_mem), hni.1, hni.2.1,
          fun h => hni.2.2.1.1 (hsub_u.subset h), by simpa [prod, not_or] using hni.2.2.2⟩


end DivStep

end Cslib.WordRAM.Multiword.Exact
