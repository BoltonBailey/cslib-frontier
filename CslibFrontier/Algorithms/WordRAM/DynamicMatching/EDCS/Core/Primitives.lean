/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.Layout

import CslibFrontier.Foundations.Data.Finset.Update
import CslibFrontier.Tactic.UpdateSimp

/-!
# Potential Algebra, Guarded Work Stacks, and Active-Vertex Sets for Dynamic EDCS

This module provides generic finite-range arithmetic lemmas for EDCS potential accounting, together
with two reusable Word-RAM data-structure primitives shared by `EDCS.Core` and `EDCS.Maintenance`:

* A guarded duplicate-free stack (`StackInv`, `pushStackCode`, `exec_pushStackCode`) used for the
  four maintenance work stacks (`ovStackL/R`, `scStackL/R`).
* A swap-with-last active-vertex list (`ActInv`, `actAddCode`, `actRemCode`, `exec_actAddCode`,
  `exec_actRemCode`) maintaining the set of vertices with positive EDCS degree in `O(1)` time.

## Main definitions

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.StackInv`: invariant for a duplicate-free stack
  guarded by a 0/1 membership flag array.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.pushStackCode`: guarded push subroutine (`≤ 26`
  steps).
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.ActInv`: invariant for a swap-with-last dense
  active-vertex list with 1-based inverse position map.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.actAddCode`, `actRemCode`: `O(1)` append and
  swap-with-last removal subroutines (`≤ 20` and `≤ 36` steps).

## Main results

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.lt_of_injOn_range_not_mem`: pigeonhole capacity
  bound for duplicate-free bounded arrays omitting an element.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.sum_update_inc_sq`, `sum_update_dec_sq`:
  exact finite-sum update identities used in potential accounting.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.StackInv.of_eq`: transport `StackInv` across
  equal length, active-prefix stack entries, and membership flags.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.ActInv.of_pos_iff`, `ActInv.of_eq`: transport
  `ActInv` across equal count, active-prefix entries, position map, and degree agreement.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.ActInv.cnt_lt_of_pos_zero`: strict capacity bound
  for an inactive vertex in an `ActInv` list.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.exec_pushStackCode`, `exec_actAddCode`,
  `exec_actRemCode`: `Basis.standard` Word-RAM execution and invariant-preservation certificates.

## Implementation notes

The capacity-bound helper `StackInv.len_lt_of_flag_zero` stays private to this module, while
`exec_pushStackCode`, `exec_actAddCode`, and `exec_actRemCode` thread the Word-RAM micro-steps from
`EDCS.Core.Layout` and re-establish `StackInv` and `ActInv` inline.
-/

public section

namespace Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

open Cslib.WordRAM

/-! ## Finite-Range Pigeonhole and Potential Sum Identities -/

/-- If `f : ℕ → ℕ` maps `[0, len)` injectively into `[0, cap) \ {v}` for some `v < cap`, then
`len < cap`. -/
theorem lt_of_injOn_range_not_mem {cap len v : ℕ} {f : ℕ → ℕ}
    (hv : v < cap)
    (hlt : ∀ i < len, f i < cap)
    (hinj : ∀ i j, i < len → j < len → f i = f j → i = j)
    (hnot : ∀ i < len, f i ≠ v) : len < cap := by
  by_contra hge
  have hcap : cap ≤ len := Nat.le_of_not_lt hge
  let S : Finset ℕ := (Finset.range cap).image f
  have hScard : S.card = cap := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hf
    exact hinj i j (lt_of_lt_of_le (Finset.mem_range.mp hi) hcap)
      (lt_of_lt_of_le (Finset.mem_range.mp hj) hcap) hf
  have hSsub : S ⊆ Finset.range cap := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (hlt i (lt_of_lt_of_le (Finset.mem_range.mp hi) hcap))
  have hSeq : S = Finset.range cap :=
    Finset.eq_of_subset_of_card_le hSsub (by rw [Finset.card_range, hScard])
  obtain ⟨i, hi, hfi⟩ := Finset.mem_image.mp (hSeq ▸ Finset.mem_range.mpr hv)
  exact hnot i (lt_of_lt_of_le (Finset.mem_range.mp hi) hcap) hfi

section SumUpdateAlgebra

variable {n : ℕ} (f : Fin n → ℕ) (k : Fin n)

/-- Incrementing one coordinate `f k` increases `∑ i, (f i)^2` by `2 * f k + 1`. -/
theorem sum_update_inc_sq :
    (∑ i : Fin n, (if i = k then f k + 1 else f i) ^ 2) =
      (∑ i : Fin n, (f i) ^ 2) + (2 * f k + 1) := by
  have hsum := Finset.sum_apply_update_add_of_mem (Finset.mem_univ k)
    (fun _ x => x ^ 2) f (f k + 1)
  simp only [Function.update_apply] at hsum
  have hsq : (f k + 1) ^ 2 = (f k) ^ 2 + (2 * f k + 1) := by ring
  omega

/-- Decrementing a positive coordinate `f k` decreases `∑ i, (f i)^2` by `2 * f k - 1`. -/
theorem sum_update_dec_sq (hpos : 1 ≤ f k) :
    (∑ i : Fin n, (if i = k then f k - 1 else f i) ^ 2) + (2 * f k - 1) =
      (∑ i : Fin n, (f i) ^ 2) := by
  have hsum := Finset.sum_apply_update_add_of_mem (Finset.mem_univ k)
    (fun _ x => x ^ 2) f (f k - 1)
  simp only [Function.update_apply] at hsum
  obtain ⟨d, hd⟩ : ∃ d, f k = d + 1 := ⟨f k - 1, by omega⟩
  have hsq : (f k - 1) ^ 2 + (2 * f k - 1) = (f k) ^ 2 := by
    rw [hd, show 2 * (d + 1) - 1 = 2 * d + 1 by omega, show d + 1 - 1 = d by omega]
    ring
  omega

end SumUpdateAlgebra

/-! ## Guarded `Nodup` Work Stack -/

/-- Generic `Nodup` guarded-stack invariant (covers `ovStackL/R`, `scStackL/R`, and `freeStack`). -/
structure StackInv (cap len : ℕ) (stack flag : ℕ → ℕ) : Prop where
  /-- Current stack length does not exceed capacity. -/
  len_le : len ≤ cap
  /-- Every entry on the stack is in bounds and has its membership flag set. -/
  mem_valid : ∀ i < len, stack i < cap ∧ flag (stack i) = 1
  /-- Stack entries are pairwise distinct. -/
  nodup : ∀ i j, i < len → j < len → stack i = stack j → i = j
  /-- Membership flags are `0`/`1` and characterize stack membership. -/
  flag_iff : ∀ v < cap, (flag v = 0 ∨ flag v = 1) ∧ (flag v = 1 ↔ ∃ i < len, stack i = v)

/-- Transport `StackInv` across equal length, active-prefix stack entries (`i < len`), and
membership flags (`v < cap`). -/
theorem StackInv.of_eq {cap len len' : ℕ} {stack stack' flag flag' : ℕ → ℕ}
    (hs : StackInv cap len stack flag) (hlen : len' = len)
    (hst : ∀ i < len, stack' i = stack i) (hfl : ∀ v < cap, flag' v = flag v) :
    StackInv cap len' stack' flag' where
  len_le := hlen.symm ▸ hs.len_le
  mem_valid i hi := by
    rw [hlen] at hi
    rw [hst i hi]
    obtain ⟨hsi_lt, hsi_fl⟩ := hs.mem_valid i hi
    exact ⟨hsi_lt, (hfl _ hsi_lt).trans hsi_fl⟩
  nodup i j hi hj heq := by
    rw [hlen] at hi hj
    rw [hst i hi, hst j hj] at heq
    exact hs.nodup i j hi hj heq
  flag_iff v hv := by
    rw [hfl v hv, hlen]
    obtain ⟨hbool, hiff⟩ := hs.flag_iff v hv
    exact ⟨hbool, hiff.trans
      ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, (hst i hi).trans h⟩,
       fun ⟨i, hi, h⟩ => ⟨i, hi, (hst i hi).symm.trans h⟩⟩⟩

private theorem StackInv.len_lt_of_flag_zero {cap len : ℕ} {stack flag : ℕ → ℕ}
    (hs : StackInv cap len stack flag) {v : ℕ} (hv : v < cap) (h0 : flag v = 0) :
    len < cap :=
  lt_of_injOn_range_not_mem hv (fun i hi => (hs.mem_valid i hi).1) hs.nodup
    fun i hi heq => by
      have := (hs.flag_iff v hv).2.mpr ⟨i, hi, heq⟩
      omega

/-- Guarded push of `vReg` onto stack `(flagPtrSlot, stackPtrSlot, lenSlot)`. -/
def pushStackCode (flagPtrSlot stackPtrSlot lenSlot : ℕ) (vReg : Fin 48) :
    Code .standard 48 :=
  .seq (loadArr rVal flagPtrSlot vReg)
    (.branch (.eq rVal rZero)
      (.seq (storeArr flagPtrSlot vReg rOne)
        (.seq (loadHdr rVal lenSlot)
          (.seq (storeArr stackPtrSlot rVal vReg)
            (.seq (ram[ rVal ← rVal + rOne ]) (storeHdr lenSlot rVal)))))
      (ram[ rVal ← rVal ]))

/-- Execution certificate for `pushStackCode` (`≤ 26` `Basis.standard` steps). -/
theorem exec_pushStackCode {w base flagPtrSlot stackPtrSlot lenSlot cap v sBase fBase : ℕ}
    {vReg : Fin 48} (hv_ne : vReg ≠ rPtr ∧ vReg ≠ rVal ∧ vReg ≠ rBase ∧ vReg ≠ rZero ∧ vReg ≠ rOne)
    {x : Data 48} (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hv_reg : x.regs vReg = v) (hv_lt : v < cap)
    (hstack_base : x.mem (base + stackPtrSlot) = sBase)
    (hflag_base : x.mem (base + flagPtrSlot) = fBase)
    (hdisj_sf : ∀ a b, a < cap → b < cap → sBase + a ≠ fBase + b)
    (hdisj_len : ∀ a < cap, base + lenSlot ≠ sBase + a ∧ base + lenSlot ≠ fBase + a)
    (hdisj_ptrs : ∀ a < cap, base + flagPtrSlot ≠ fBase + a ∧ base + stackPtrSlot ≠ fBase + a ∧
      base + flagPtrSlot ≠ sBase + a ∧ base + stackPtrSlot ≠ sBase + a ∧
      base + lenSlot ≠ base + flagPtrSlot ∧ base + lenSlot ≠ base + stackPtrSlot)
    (hs : StackInv cap (x.mem (base + lenSlot)) (fun i => x.mem (sBase + i))
      (fun u => x.mem (fBase + u)))
    (hfit_slots : Fits w (base + flagPtrSlot) ∧ Fits w (base + stackPtrSlot) ∧
      Fits w (base + lenSlot))
    (hfit_arr : Fits w (fBase + cap) ∧ Fits w (sBase + cap)) :
    ∃ y, ExecWithin w (pushStackCode flagPtrSlot stackPtrSlot lenSlot vReg) x y 26 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → y.regs i = x.regs i) ∧
      StackInv cap (y.mem (base + lenSlot)) (fun i => y.mem (sBase + i))
        (fun u => y.mem (fBase + u)) ∧
      y.mem (fBase + v) = 1 ∧
      y.mem (base + lenSlot) ≤ x.mem (base + lenSlot) + 1 ∧
      (∀ a, a ≠ base + lenSlot → a ≠ fBase + v → (∀ i < cap, a ≠ sBase + i) →
        y.mem a = x.mem a) := by
  obtain ⟨hv_ptr, hv_val, -⟩ := hv_ne
  obtain ⟨hfl_fit, hst_fit, hlen_fit⟩ := hfit_slots
  obtain ⟨hf_fit, hs_fit⟩ := hfit_arr
  -- Step 1: Read `flag[v]` into `rVal`.
  obtain ⟨x1, e1, m1, hrest1⟩ := exec_loadArr_step (ptrSlot := flagPtrSlot) (dst := rVal)
    (by decide) hv_ptr hb hv_reg hfl_fit (hflag_base.symm ▸ by fits)
  obtain ⟨b1, rv1, rr1⟩ := hrest1
  rw [hflag_base] at rv1
  rcases (hs.flag_iff v hv_lt).1 with hfv0 | hfv1
  · -- Branch 1 (`flag[v] = 0`): mark flagged, append `v` to stack, and increment `len`.
    have hc : (Cond.eq rVal rZero).Holds x1 := by
      rw [Cond.holds_eq, rv1, hfv0, rr1 rZero (by decide) (by decide), h0]
    have hlt_cap := hs.len_lt_of_flag_zero hv_lt hfv0
    have hv1 : x1.regs vReg = v := (rr1 vReg hv_ptr hv_val).trans hv_reg
    have h1_1 : x1.regs rOne = 1 := (rr1 rOne (by decide) (by decide)).trans h1
    have hfb1 : x1.mem (base + flagPtrSlot) = fBase := m1.symm ▸ hflag_base
    obtain ⟨x2, e2, b2, hrest2⟩ := exec_storeArr_step (ptrSlot := flagPtrSlot) (src := rOne)
      hv_ptr (by decide) b1 hv1 h1_1 hfl_fit (hfb1.symm ▸ by fits)
    obtain ⟨rr2, mf2, fm2⟩ := hrest2
    rw [hfb1] at mf2 fm2
    have hlen2 : x2.mem (base + lenSlot) = x.mem (base + lenSlot) :=
      (fm2 _ (hdisj_len v hv_lt).2).trans (congrFun m1 _)
    obtain ⟨x3, e3, m3, hrest3⟩ := exec_loadHdr_step (slot := lenSlot) (dst := rVal)
      (by decide) b2 hlen_fit
    obtain ⟨b3, rv3, rr3⟩ := hrest3
    obtain ⟨-, hst_ne_fv, -⟩ := hdisj_ptrs v hv_lt
    have hsb3 : x3.mem (base + stackPtrSlot) = sBase :=
      m3.symm ▸ (fm2 _ hst_ne_fv).trans (m1.symm ▸ hstack_base)
    obtain ⟨x4, e4, b4, hrest4⟩ := exec_storeArr_step (ptrSlot := stackPtrSlot) (idx := rVal)
      (src := vReg) (by decide) hv_ptr b3 (rv3.trans hlen2)
      ((rr3 vReg hv_ptr hv_val).trans ((rr2 vReg hv_ptr).trans hv1)) hst_fit (hsb3.symm ▸ by fits)
    obtain ⟨rr4, ms4, fm4⟩ := hrest4
    rw [hsb3] at ms4 fm4
    obtain ⟨_, x6, e5, e6, hrest6⟩ := exec_addOne_storeHdr_step (w := w) (base := base)
      (slot := lenSlot) (dst := rVal) (src := rVal) (by decide) (by decide)
      b4 ((rr4 rVal (by decide)).trans (rv3.trans hlen2))
      ((rr4 rOne (by decide)).trans ((rr3 rOne (by decide) (by decide)).trans
        ((rr2 rOne (by decide)).trans h1_1)))
      (hs_fit.of_le (by omega)) hlen_fit
    obtain ⟨b6, -, rr56, ml6, fm6⟩ := hrest6
    have hframe a (h1 : a ≠ base + lenSlot) (h2 : a ≠ fBase + v)
        (h3 : a ≠ sBase + x.mem (base + lenSlot)) : x6.mem a = x.mem a :=
      (fm6 a h1).trans ((fm4 a h3).trans
        ((congrFun m3 a).trans ((fm2 a h2).trans (congrFun m1 a))))
    have hfv6 : x6.mem (fBase + v) = 1 :=
      (fm6 _ (hdisj_len v hv_lt).2.symm).trans
        ((fm4 _ (hdisj_sf _ _ hlt_cap hv_lt).symm).trans ((congrFun m3 _).trans mf2))
    have hst6 : x6.mem (sBase + x.mem (base + lenSlot)) = v :=
      (fm6 _ (hdisj_len _ hlt_cap).1.symm).trans ms4
    have hst_old i (hi : i < x.mem (base + lenSlot)) : x6.mem (sBase + i) = x.mem (sBase + i) :=
      hframe _ (hdisj_len i (by omega)).1.symm (hdisj_sf i v (by omega) hv_lt) (by omega)
    have hfl_ne u (hu : u < cap) (huv : u ≠ v) : x6.mem (fBase + u) = x.mem (fBase + u) :=
      hframe _ (hdisj_len u hu).2.symm (by omega) (hdisj_sf _ u hlt_cap hu).symm
    have hnv k (hk : k < x.mem (base + lenSlot)) (heq : x6.mem (sBase + k) = v) : False :=
      Nat.zero_ne_one (hfv0.symm.trans
        ((hs.flag_iff v hv_lt).2.mpr ⟨k, hk, (hst_old k hk).symm.trans heq⟩))
    have hs6 : StackInv cap (x6.mem (base + lenSlot)) (fun i => x6.mem (sBase + i))
        (fun u => x6.mem (fBase + u)) := by
      rw [ml6]
      refine ⟨by omega, fun i hi => ?_, fun i j hi hj heq => ?_, fun u hu => ?_⟩
      · by_cases hlt : i < x.mem (base + lenSlot)
        · rw [hst_old i hlt]
          obtain ⟨hsi_lt, hsi_fl⟩ := hs.mem_valid i hlt
          exact ⟨hsi_lt, (eq_or_ne (x.mem (sBase + i)) v).elim (·.symm ▸ hfv6)
            fun huv => (hfl_ne _ hsi_lt huv).trans hsi_fl⟩
        · exact (show i = x.mem (base + lenSlot) by omega) ▸ ⟨hst6.symm ▸ hv_lt, hst6.symm ▸ hfv6⟩
      · by_cases hi' : i < x.mem (base + lenSlot) <;> by_cases hj' : j < x.mem (base + lenSlot)
        · exact hs.nodup i j hi' hj' ((hst_old i hi').symm.trans (heq.trans (hst_old j hj')))
        · exact absurd (heq.trans ((show j = x.mem (base + lenSlot) by omega) ▸ hst6)) (hnv i hi')
        · exact absurd (heq.symm.trans ((show i = x.mem (base + lenSlot) by omega) ▸ hst6))
            (hnv j hj')
        · omega
      · rcases eq_or_ne u v with rfl | huv
        · exact ⟨Or.inr hfv6, ⟨fun _ => ⟨_, by omega, hst6⟩, fun _ => hfv6⟩⟩
        · rw [hfl_ne u hu huv]
          obtain ⟨hbool, hiff⟩ := hs.flag_iff u hu
          refine ⟨hbool, ⟨fun h1u => ?_, fun ⟨i, hi, hst⟩ => ?_⟩⟩
          · obtain ⟨i, hi, hst⟩ := hiff.mp h1u
            exact ⟨i, by omega, (hst_old i hi).trans hst⟩
          · by_cases hlt : i < x.mem (base + lenSlot)
            · exact hiff.mpr ⟨i, hlt, (hst_old i hlt).symm.trans hst⟩
            · obtain rfl : i = x.mem (base + lenSlot) := by omega
              exact absurd (hst6.symm.trans hst).symm huv
    have hbody := e2.seq (e3.seq (e4.seq (e5.seq e6)))
    refine ⟨x6, (e1.seq (hbody.branch_pos hc)).mono (by omega), b6, ?_, hs6, hfv6,
      by omega, fun a h1' h2' h3' => hframe a h1' h2' (h3' _ hlt_cap)⟩
    intro i hi1 hi2
    exact (rr56 i hi1 hi2).trans ((rr4 i hi1).trans
      ((rr3 i hi1 hi2).trans ((rr2 i hi1).trans (rr1 i hi1 hi2))))
  · -- Branch 2 (`flag[v] = 1`): already queued; execute no-op.
    have hnc : ¬(Cond.eq rVal rZero).Holds x1 := by
      rw [Cond.holds_eq, rv1, hfv1, rr1 rZero (by decide) (by decide), h0]
      omega
    refine ⟨x1, (e1.seq ((exec_nop_step rVal x1).branch_neg hnc)).mono (by omega), b1,
      rr1, m1 ▸ hs, m1 ▸ hfv1, m1 ▸ Nat.le_succ _, fun a _ _ _ => congrFun m1 a⟩

/-! ## Swap-With-Last Active-Vertex Set -/

/-- Generic active-vertex set invariant (`actL/actLPos` and `actR/actRPos`). -/
structure ActInv (cap cnt : ℕ) (act actPos deg : ℕ → ℕ) : Prop where
  /-- Active count does not exceed capacity. -/
  cnt_le : cnt ≤ cap
  /-- Every slot `i < cnt` holds a valid vertex `u` with inverse position `i + 1` and
  `deg u > 0`. -/
  act_valid : ∀ i < cnt, act i < cap ∧ actPos (act i) = i + 1 ∧ 0 < deg (act i)
  /-- Inverse position map is `0` for degree-`0` vertices and `i + 1` for positive-degree ones. -/
  pos_valid : ∀ v < cap,
    (deg v = 0 → actPos v = 0) ∧
    (0 < deg v → ∃ i < cnt, actPos v = i + 1 ∧ act i = v)

/-- Transport `ActInv` across equal count, active-prefix entries (`i < cnt`), position map, and
zero/nonzero degree agreement. -/
theorem ActInv.of_pos_iff {cap cnt cnt' : ℕ} {a a' p p' d d' : ℕ → ℕ}
    (h : ActInv cap cnt a p d) (hc : cnt' = cnt)
    (ha : ∀ i < cnt, a' i = a i) (hp : ∀ u < cap, p' u = p u)
    (hd : ∀ u < cap, (d' u = 0 ↔ d u = 0)) : ActInv cap cnt' a' p' d' where
  cnt_le := hc ▸ h.cnt_le
  act_valid i hi := by
    rw [hc] at hi
    obtain ⟨hv_lt, hv_pos, hv_deg⟩ := h.act_valid i hi
    rw [ha i hi, hp _ hv_lt]
    refine ⟨hv_lt, hv_pos, ?_⟩
    have hiff := hd _ hv_lt
    omega
  pos_valid u hu := by
    rw [hp u hu]
    have hiff := hd u hu
    refine ⟨fun h0 => (h.pos_valid u hu).1 (hiff.mp h0), fun hpos => ?_⟩
    obtain ⟨i, hi, h1, h2⟩ := (h.pos_valid u hu).2 (by omega)
    exact ⟨i, hc ▸ hi, h1, (ha i hi).trans h2⟩

/-- Transport `ActInv` across equal count, active-prefix entries (`i < cnt`), position map, and
vertex degrees. -/
theorem ActInv.of_eq {cap cnt cnt' : ℕ} {a a' p p' d d' : ℕ → ℕ}
    (h : ActInv cap cnt a p d) (hc : cnt' = cnt)
    (ha : ∀ i < cnt, a' i = a i) (hp : ∀ u < cap, p' u = p u)
    (hd : ∀ u < cap, d' u = d u) : ActInv cap cnt' a' p' d' :=
  h.of_pos_iff hc ha hp fun u hu => by rw [hd u hu]

/-- If vertex `v < cap` is currently absent (`actPos v = 0`), the active count is strictly below
`cap`. -/
theorem ActInv.cnt_lt_of_pos_zero {cap cnt : ℕ} {act actPos deg : ℕ → ℕ}
    (ha : ActInv cap cnt act actPos deg) {v : ℕ} (hv : v < cap) (h0 : actPos v = 0) :
    cnt < cap :=
  lt_of_injOn_range_not_mem hv (fun i hi => (ha.act_valid i hi).1)
    (fun i j hi hj heq => by
      obtain ⟨_, hpi, _⟩ := ha.act_valid i hi
      obtain ⟨_, hpj, _⟩ := ha.act_valid j hj
      rw [heq] at hpi
      omega)
    fun i hi heq => by
      obtain ⟨_, hp, _⟩ := ha.act_valid i hi
      rw [heq] at hp
      omega

/-- Append vertex `vReg` to active list `(actPtr, posPtr, cntSlot)` when its degree becomes `1`. -/
def actAddCode (actPtr posPtr cntSlot : ℕ) (vReg : Fin 48) : Code .standard 48 :=
  .seq (loadHdr rVal cntSlot)
    (.seq (storeArr actPtr rVal vReg)
      (.seq (ram[ rVal ← rVal + rOne ])
        (.seq (storeHdr cntSlot rVal) (storeArr posPtr vReg rVal))))

/-- Swap-with-last remove vertex `vReg` from active list `(actPtr, posPtr, cntSlot)` when its
degree drops to `0`. -/
def actRemCode (actPtr posPtr cntSlot : ℕ) (vReg : Fin 48) : Code .standard 48 :=
  .seq (loadHdr rVal cntSlot)
    (.seq (ram[ rVal ← rVal - rOne ])
      (.seq (storeHdr cntSlot rVal)
        (.seq (loadArr rVal2 actPtr rVal)
          (.seq (loadArr rVal3 posPtr vReg)
            (.seq (ram[ rVal3 ← rVal3 - rOne ])
              (.seq (storeArr actPtr rVal3 rVal2)
                (.seq (ram[ rVal3 ← rVal3 + rOne ])
                  (.seq (storeArr posPtr rVal2 rVal3)
                    (storeArr posPtr vReg rZero)))))))))

/-- Execution certificate for `actAddCode` (`≤ 20` `Basis.standard` steps). -/
theorem exec_actAddCode {w base actPtr posPtr cntSlot cap v aBase pBase : ℕ}
    {vReg : Fin 48} (hv_ne : vReg ≠ rPtr ∧ vReg ≠ rVal ∧ vReg ≠ rBase ∧ vReg ≠ rOne)
    {deg : ℕ → ℕ} {x : Data 48}
    (hb : x.regs rBase = base) (h1 : x.regs rOne = 1) (hv_reg : x.regs vReg = v)
    (hv_lt : v < cap)
    (hact_base : x.mem (base + actPtr) = aBase) (hpos_base : x.mem (base + posPtr) = pBase)
    (hdisj_ap : ∀ a b, a < cap → b < cap → aBase + a ≠ pBase + b)
    (hdisj_cnt : ∀ a < cap, base + cntSlot ≠ aBase + a ∧ base + cntSlot ≠ pBase + a)
    (hdisj_ptrs : ∀ a < cap, base + actPtr ≠ aBase + a ∧ base + posPtr ≠ aBase + a ∧
      base + actPtr ≠ pBase + a ∧ base + posPtr ≠ pBase + a ∧
      base + cntSlot ≠ base + actPtr ∧ base + cntSlot ≠ base + posPtr)
    (ha_old : ActInv cap (x.mem (base + cntSlot)) (fun i => x.mem (aBase + i))
      (fun u => x.mem (pBase + u)) (fun u => if u = v then 0 else deg u))
    (hdeg_v : 0 < deg v)
    (hfit_slots : Fits w (base + actPtr) ∧ Fits w (base + posPtr) ∧ Fits w (base + cntSlot))
    (hfit_arr : Fits w (aBase + cap) ∧ Fits w (pBase + cap)) :
    ∃ y, ExecWithin w (actAddCode actPtr posPtr cntSlot vReg) x y 20 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → y.regs i = x.regs i) ∧
      ActInv cap (y.mem (base + cntSlot)) (fun i => y.mem (aBase + i))
        (fun u => y.mem (pBase + u)) deg ∧
      (∀ a, a ≠ base + cntSlot → a ≠ aBase + x.mem (base + cntSlot) → a ≠ pBase + v →
        y.mem a = x.mem a) := by
  obtain ⟨hv_ptr, hv_val, -⟩ := hv_ne
  obtain ⟨hact_fit, hpos_fit, hcnt_fit⟩ := hfit_slots
  obtain ⟨ha_fit, hp_fit⟩ := hfit_arr
  have hpv0 : x.mem (pBase + v) = 0 := (ha_old.pos_valid v hv_lt).1 (by simp)
  have hcnt_lt : x.mem (base + cntSlot) < cap := ha_old.cnt_lt_of_pos_zero hv_lt hpv0
  -- Steps 1–4: Load `cnt`, store `act[cnt] := v`, increment `cnt`, and store `pos[v] := cnt + 1`.
  obtain ⟨x1, e1, m1, hrest1⟩ := exec_loadHdr_step (slot := cntSlot) (dst := rVal)
    (by decide) hb hcnt_fit
  obtain ⟨b1, rv1, rr1⟩ := hrest1
  have hv1 : x1.regs vReg = v := (rr1 vReg hv_ptr hv_val).trans hv_reg
  have hab1 : x1.mem (base + actPtr) = aBase := m1.symm ▸ hact_base
  obtain ⟨x2, e2, b2, hrest2⟩ := exec_storeArr_step (ptrSlot := actPtr) (idx := rVal) (src := vReg)
    (by decide) hv_ptr b1 rv1 hv1 hact_fit (hab1.symm ▸ by fits)
  obtain ⟨rr2, ma2, fm2⟩ := hrest2
  rw [hab1] at ma2 fm2
  have h1_2 : x2.regs rOne = 1 :=
    (rr2 rOne (by decide)).trans ((rr1 rOne (by decide) (by decide)).trans h1)
  obtain ⟨_, x4, e3, e4, hrest4⟩ := exec_addOne_storeHdr_step (w := w) (base := base)
    (slot := cntSlot) (dst := rVal) (src := rVal) (by decide) (by decide)
    b2 ((rr2 rVal (by decide)).trans rv1) h1_2 (ha_fit.of_le (by omega)) hcnt_fit
  obtain ⟨b4, hrv4, rr34, mc4, fm4⟩ := hrest4
  have hv4 : x4.regs vReg = v := (rr34 vReg hv_ptr hv_val).trans ((rr2 vReg hv_ptr).trans hv1)
  obtain ⟨-, hpos_ne_act, -, hrest_p⟩ := hdisj_ptrs _ hcnt_lt
  obtain ⟨-, -, hcnt_ne_pos⟩ := hrest_p
  have hpb4 : x4.mem (base + posPtr) = pBase :=
    (fm4 _ hcnt_ne_pos.symm).trans ((fm2 _ hpos_ne_act).trans (m1.symm ▸ hpos_base))
  obtain ⟨x5, e5, b5, hrest5⟩ := exec_storeArr_step (ptrSlot := posPtr) (idx := vReg) (src := rVal)
    hv_ptr (by decide) b4 hv4 hrv4 hpos_fit (hpb4.symm ▸ by fits)
  obtain ⟨rr5, mp5, fm5⟩ := hrest5
  rw [hpb4] at mp5 fm5
  -- Assemble memory frame and updated `ActInv`.
  have hframe a (h1 : a ≠ base + cntSlot) (h2 : a ≠ aBase + x.mem (base + cntSlot))
      (h3 : a ≠ pBase + v) : x5.mem a = x.mem a :=
    (fm5 a h3).trans ((fm4 a h1).trans ((fm2 a h2).trans (congrFun m1 a)))
  have hc5 : x5.mem (base + cntSlot) = x.mem (base + cntSlot) + 1 :=
    (fm5 _ (hdisj_cnt v hv_lt).2).trans mc4
  have ha5 : x5.mem (aBase + x.mem (base + cntSlot)) = v :=
    (fm5 _ (hdisj_ap _ _ hcnt_lt hv_lt)).trans
      ((fm4 _ (hdisj_cnt _ hcnt_lt).1.symm).trans ma2)
  have ha_old_eq i (hi : i < x.mem (base + cntSlot)) : x5.mem (aBase + i) = x.mem (aBase + i) :=
    hframe _ (hdisj_cnt i (by omega)).1.symm (by omega) (hdisj_ap i v (by omega) hv_lt)
  have hp_old_eq u (hu : u < cap) (huv : u ≠ v) : x5.mem (pBase + u) = x.mem (pBase + u) :=
    hframe _ (hdisj_cnt u hu).2.symm (hdisj_ap _ u hcnt_lt hu).symm (by omega)
  have hact_new : ActInv cap (x5.mem (base + cntSlot)) (fun i => x5.mem (aBase + i))
      (fun u => x5.mem (pBase + u)) deg := by
    rw [hc5]
    refine ⟨by omega, fun i hi => ?_, fun u hu => ?_⟩
    · by_cases hlt : i < x.mem (base + cntSlot)
      · rw [ha_old_eq i hlt]
        obtain ⟨hai_lt, hai_pos, hai_deg⟩ := ha_old.act_valid i hlt
        have hne_v : x.mem (aBase + i) ≠ v := fun heq => by simp [heq] at hai_deg
        rw [hp_old_eq _ hai_lt hne_v]
        exact ⟨hai_lt, hai_pos, by simpa [hne_v] using hai_deg⟩
      · obtain rfl : i = x.mem (base + cntSlot) := by omega
        exact ⟨ha5.symm ▸ hv_lt, ha5.symm ▸ mp5, ha5.symm ▸ hdeg_v⟩
    · rcases eq_or_ne u v with rfl | huv
      · exact ⟨fun h0 => by omega, fun _ => ⟨_, by omega, mp5, ha5⟩⟩
      · rw [hp_old_eq u hu huv]
        obtain ⟨hdeg0, hdeg_pos⟩ := ha_old.pos_valid u hu
        simp only [huv, ↓reduceIte] at hdeg0 hdeg_pos
        exact ⟨hdeg0, fun hpos => match hdeg_pos hpos with
          | ⟨i, hi, hp_eq, ha_eq⟩ => ⟨i, by omega, hp_eq, (ha_old_eq i hi).trans ha_eq⟩⟩
  exact ⟨x5, (e1.seq (e2.seq (e3.seq (e4.seq e5)))).mono (by omega), b5,
    fun i hi1 hi2 => (rr5 i hi1).trans ((rr34 i hi1 hi2).trans ((rr2 i hi1).trans (rr1 i hi1 hi2))),
    hact_new, hframe⟩

/-- Execution certificate for `actRemCode` (`≤ 36` `Basis.standard` steps). -/
theorem exec_actRemCode {w base actPtr posPtr cntSlot cap v aBase pBase : ℕ}
    {vReg : Fin 48}
    (hv_ne : vReg ≠ rPtr ∧ vReg ≠ rVal ∧ vReg ≠ rVal2 ∧ vReg ≠ rVal3 ∧ vReg ≠ rBase ∧
      vReg ≠ rZero ∧ vReg ≠ rOne)
    {deg : ℕ → ℕ} {x : Data 48}
    (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hv_reg : x.regs vReg = v) (hv_lt : v < cap)
    (hact_base : x.mem (base + actPtr) = aBase) (hpos_base : x.mem (base + posPtr) = pBase)
    (hdisj_ap : ∀ a b, a < cap → b < cap → aBase + a ≠ pBase + b)
    (hdisj_cnt : ∀ a < cap, base + cntSlot ≠ aBase + a ∧ base + cntSlot ≠ pBase + a)
    (hdisj_ptrs : ∀ a < cap, base + actPtr ≠ aBase + a ∧ base + posPtr ≠ aBase + a ∧
      base + actPtr ≠ pBase + a ∧ base + posPtr ≠ pBase + a ∧
      base + cntSlot ≠ base + actPtr ∧ base + cntSlot ≠ base + posPtr)
    (ha_old : ActInv cap (x.mem (base + cntSlot)) (fun i => x.mem (aBase + i))
      (fun u => x.mem (pBase + u)) (fun u => if u = v then 1 else deg u))
    (hdeg_v : deg v = 0)
    (hfit_slots : Fits w (base + actPtr) ∧ Fits w (base + posPtr) ∧ Fits w (base + cntSlot))
    (hfit_arr : Fits w (aBase + cap) ∧ Fits w (pBase + cap)) :
    ∃ y, ExecWithin w (actRemCode actPtr posPtr cntSlot vReg) x y 36 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → y.regs i = x.regs i) ∧
      ActInv cap (y.mem (base + cntSlot)) (fun i => y.mem (aBase + i))
        (fun u => y.mem (pBase + u)) deg ∧
      (∀ a, a ≠ base + cntSlot →
        (∀ i < cap, a ≠ aBase + i) → (∀ u < cap, a ≠ pBase + u) →
        y.mem a = x.mem a) := by
  obtain ⟨hact_fit, hpos_fit, hcnt_fit⟩ := hfit_slots
  obtain ⟨ha_fit, hp_fit⟩ := hfit_arr
  obtain ⟨hv_ptr, hv_val, hv_val2, hv_rest⟩ := hv_ne
  obtain ⟨hv_val3, -⟩ := hv_rest
  obtain ⟨posV, hposV_lt, hposV_eq, hactV_eq⟩ := (ha_old.pos_valid v hv_lt).2 (by simp)
  have hcnt_le := ha_old.cnt_le
  set lastIdx := x.mem (base + cntSlot) - 1
  have hlastIdx_lt : lastIdx < cap := by omega
  obtain ⟨hlastV_lt, hlastV_pos, hlastV_deg⟩ := ha_old.act_valid lastIdx (by omega)
  set lastV := x.mem (aBase + lastIdx)
  obtain ⟨-, -, -, hrest_l⟩ := hdisj_ptrs lastIdx hlastIdx_lt
  obtain ⟨-, hcnt_act_ne, hcnt_pos_ne⟩ := hrest_l
  obtain ⟨x1, e1, m1, hrest1⟩ := exec_loadHdr_step (slot := cntSlot) (dst := rVal)
    (by decide) hb hcnt_fit
  obtain ⟨b1, rv1, rr1⟩ := hrest1
  have h1_1 : x1.regs rOne = 1 := (rr1 rOne (by decide) (by decide)).trans h1
  obtain ⟨_, x3, e2, e3, hrest3⟩ := exec_subOne_storeHdr_step (w := w) (base := base)
    (slot := cntSlot) (v := x.mem (base + cntSlot)) (dst := rVal) (src := rVal)
    (by decide) (by decide) b1 rv1 h1_1 (by fits) hcnt_fit
  obtain ⟨b3, hrv3, rr23, mc3, fm3⟩ := hrest3
  have hab3 : x3.mem (base + actPtr) = aBase :=
    (fm3 _ hcnt_act_ne.symm).trans ((congrFun m1 _).trans hact_base)
  obtain ⟨x4, e4, m4, hrest4⟩ := exec_loadArr_step (ptrSlot := actPtr) (dst := rVal2) (idx := rVal)
    (by decide) (by decide) b3 hrv3 hact_fit (hab3.symm ▸ by fits)
  obtain ⟨b4, rv4, rr4⟩ := hrest4
  have hrv4 : x4.regs rVal2 = lastV :=
    (hab3 ▸ rv4).trans ((fm3 _ (hdisj_cnt lastIdx hlastIdx_lt).1.symm).trans (congrFun m1 _))
  have hv4 : x4.regs vReg = v := (rr4 vReg hv_ptr hv_val2).trans
    ((rr23 vReg hv_ptr hv_val).trans ((rr1 vReg hv_ptr hv_val).trans hv_reg))
  have hpb4 : x4.mem (base + posPtr) = pBase :=
    (congrFun m4 _).trans ((fm3 _ hcnt_pos_ne.symm).trans ((congrFun m1 _).trans hpos_base))
  obtain ⟨x5, e5, m5, hrest5⟩ := exec_loadArr_step (ptrSlot := posPtr) (dst := rVal3) (idx := vReg)
    (by decide) hv_ptr b4 hv4 hpos_fit (hpb4.symm ▸ by fits)
  obtain ⟨b5, rv5, rr5⟩ := hrest5
  have h1_5 : x5.regs rOne = 1 :=
    (rr5 rOne (by decide) (by decide)).trans ((rr4 rOne (by decide) (by decide)).trans
      ((rr23 rOne (by decide) (by decide)).trans h1_1))
  have hrv2_5 : x5.regs rVal2 = lastV := (rr5 rVal2 (by decide) (by decide)).trans hrv4
  have hab5 : x5.mem (base + actPtr) = aBase := (congrFun m5 _).trans ((congrFun m4 _).trans hab3)
  obtain ⟨_, x7, e6, e7, hrest7⟩ := exec_subOne_storeArr_step (w := w) (base := base)
    (ptrSlot := actPtr) (idx := rVal3) (idxSrc := rVal3) (valReg := rVal2)
    (by decide) (by decide) (by decide) (by decide) b5
    ((hpb4 ▸ rv5).trans ((congrFun m4 _).trans
      ((fm3 _ (hdisj_cnt v hv_lt).2.symm).trans ((congrFun m1 _).trans hposV_eq))))
    h1_5 hrv2_5 hact_fit (hab5.symm ▸ by fits)
  obtain ⟨b7, hrv3_7, rr67, ma7, fm7⟩ := hrest7
  rw [hab5] at ma7 fm7
  have e8 := exec_addOne_step (w := w) (dst := rVal3) hrv3_7
    ((rr67 rOne (by decide) (by decide)).trans h1_5) (by fits)
  obtain ⟨-, hpos_act_posV, -⟩ := hdisj_ptrs posV (by omega)
  have hpb8 : (x7.set rVal3 (posV + 1)).mem (base + posPtr) = pBase :=
    (fm7 _ hpos_act_posV).trans ((congrFun m5 _).trans hpb4)
  obtain ⟨x9, e9, b9, hrest9⟩ := exec_storeArr_step (ptrSlot := posPtr) (idxVal := lastV)
    (val := posV + 1) (idx := rVal2) (src := rVal3) (x := x7.set rVal3 (posV + 1)) (by decide)
    (by decide) (by update_simp using b7)
    (by update_simp using (rr67 rVal2 (by decide) (by decide)).trans hrv2_5)
    (by update_simp) hpos_fit (hpb8.symm ▸ by fits)
  obtain ⟨rr9, mp9, fm9⟩ := hrest9
  rw [hpb8] at mp9 fm9
  obtain ⟨-, -, -, hpos_pos_lastV, -⟩ := hdisj_ptrs lastV hlastV_lt
  have hpb9 : x9.mem (base + posPtr) = pBase := (fm9 _ hpos_pos_lastV).trans hpb8
  obtain ⟨x10, e10, b10, hrest10⟩ := exec_storeArr_step (ptrSlot := posPtr) (idxVal := v) (val := 0)
    (idx := vReg) (src := rZero) hv_ptr (by decide) b9
    (by
      rw [rr9 vReg hv_ptr]
      update_simp using (rr67 vReg hv_ptr hv_val3).trans ((rr5 vReg hv_ptr hv_val3).trans hv4))
    (by
      rw [rr9 rZero (by decide)]
      update_simp
      rw [rr67 _ (by decide) (by decide), rr5 _ (by decide) (by decide),
        rr4 _ (by decide) (by decide), rr23 _ (by decide) (by decide),
        rr1 _ (by decide) (by decide), h0])
    hpos_fit (hpb9.symm ▸ by fits)
  obtain ⟨rr10, mp10, fm10⟩ := hrest10
  rw [hpb9] at mp10 fm10
  have hframe_mem a (h1 : a ≠ base + cntSlot) (h2 : a ≠ aBase + posV) (h3 : a ≠ pBase + lastV)
      (h4 : a ≠ pBase + v) : x10.mem a = x.mem a :=
    (fm10 a h4).trans ((fm9 a h3).trans ((fm7 a h2).trans
      (m5.symm ▸ m4.symm ▸ (fm3 a h1).trans (congrFun m1 a))))
  have hc10 : x10.mem (base + cntSlot) = lastIdx :=
    (fm10 _ (hdisj_cnt v hv_lt).2).trans ((fm9 _ (hdisj_cnt lastV hlastV_lt).2).trans
      ((fm7 _ (hdisj_cnt posV (by omega)).1).trans
        ((congrFun m5 _).trans ((congrFun m4 _).trans mc3))))
  have ha_posV : x10.mem (aBase + posV) = lastV :=
    (fm10 _ (hdisj_ap posV v (by omega) hv_lt)).trans
      ((fm9 _ (hdisj_ap posV lastV (by omega) hlastV_lt)).trans ma7)
  have hp_lv (hne : lastV ≠ v) : x10.mem (pBase + lastV) = posV + 1 :=
    (fm10 _ (by omega)).trans mp9
  have hact_new : ActInv cap (x10.mem (base + cntSlot)) (fun i => x10.mem (aBase + i))
      (fun u => x10.mem (pBase + u)) deg := by
    rw [hc10]
    refine ⟨by omega, fun i hi => ?_, fun u hu => ?_⟩
    · by_cases hip : i = posV
      · subst hip
        have hlv_ne_v : lastV ≠ v := fun heq => by
          rw [heq, hposV_eq] at hlastV_pos
          omega
        rw [ha_posV, hp_lv hlv_ne_v]
        simp only [hlv_ne_v, ↓reduceIte] at hlastV_deg
        exact ⟨hlastV_lt, rfl, hlastV_deg⟩
      · have hia : x10.mem (aBase + i) = x.mem (aBase + i) :=
          hframe_mem _ (hdisj_cnt i (by omega)).1.symm (by omega)
            (hdisj_ap i lastV (by omega) hlastV_lt) (hdisj_ap i v (by omega) hv_lt)
        obtain ⟨hai_lt, hai_pos, hai_deg⟩ := ha_old.act_valid i (by omega)
        have hne_v : x.mem (aBase + i) ≠ v := fun heq => by
          rw [heq, hposV_eq] at hai_pos
          omega
        have hne_lv : x.mem (aBase + i) ≠ lastV := fun heq => by
          rw [heq, hlastV_pos] at hai_pos
          omega
        rw [hia, hframe_mem _ (hdisj_cnt _ hai_lt).2.symm (hdisj_ap posV _ (by omega) hai_lt).symm
          (by omega) (by omega)]
        simp only [hne_v, ↓reduceIte] at hai_deg
        exact ⟨hai_lt, hai_pos, hai_deg⟩
    · by_cases huv : u = v
      · exact huv ▸ ⟨fun _ => mp10, fun hpos => absurd hdeg_v (by omega)⟩
      · by_cases hulv : u = lastV
        · subst hulv
          simp only [huv, ↓reduceIte] at hlastV_deg
          have hposV_lt_last : posV < lastIdx := Nat.lt_of_le_of_ne (by omega) fun hEq =>
            huv (hactV_eq.symm.trans (congrArg (fun k => x.mem (aBase + k)) hEq)).symm
          exact ⟨fun h0 => absurd h0 (by omega), fun _ => ⟨posV, hposV_lt_last, hp_lv huv, ha_posV⟩⟩
        · rw [hframe_mem _ (hdisj_cnt u hu).2.symm (hdisj_ap posV u (by omega) hu).symm
            (by omega) (by omega)]
          obtain ⟨hdeg0, hdeg_pos⟩ := ha_old.pos_valid u hu
          simp only [huv, ↓reduceIte] at hdeg0 hdeg_pos
          refine ⟨hdeg0, fun hpos => ?_⟩
          obtain ⟨i, hi, hp_eq, ha_eq⟩ := hdeg_pos hpos
          have hi_ne_last : i ≠ lastIdx := fun heq => hulv (heq ▸ ha_eq).symm
          have hi_ne_posV : i ≠ posV := fun heq => huv ((heq ▸ ha_eq).symm.trans hactV_eq)
          have hia : x10.mem (aBase + i) = x.mem (aBase + i) :=
            hframe_mem _ (hdisj_cnt i (by omega)).1.symm (by omega)
              (hdisj_ap i lastV (by omega) hlastV_lt) (hdisj_ap i v (by omega) hv_lt)
          exact ⟨i, Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hi) hi_ne_last, hp_eq, hia.trans ha_eq⟩
  exact ⟨x10, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq
      (e9.seq e10))))))))).mono (by omega), b10,
    fun i hi1 hi2 hi3 hi4 => by
      rw [rr10 i hi1, rr9 i hi1]
      simp only [Data.set, Function.update_of_ne hi4]
      exact (rr67 i hi1 hi4).trans ((rr5 i hi1 hi4).trans ((rr4 i hi1 hi3).trans
        ((rr23 i hi1 hi2).trans (rr1 i hi1 hi2)))),
    hact_new,
    fun a h1 h2 h3 => hframe_mem a h1 (h2 posV (by omega)) (h3 lastV hlastV_lt) (h3 v hv_lt)⟩

end Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

end
