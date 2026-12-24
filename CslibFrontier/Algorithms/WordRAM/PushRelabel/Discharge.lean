/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.PushRelabel.Core
public import CslibFrontier.Algorithms.WordRAM.PushRelabel.Internal
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.List.RowMajorFinRange
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Inner `discharge` and outer relabel-to-front loop lowering

Word-RAM execution proofs for `relabelCode`, `admissibleCode`, `pushBody`, `advanceCode`,
`dischargeCode`, `shiftOrderCode`, and `outerCode` (`outerCode_spec`) against the pure
current-arc discharge and move-to-front loops of `Cslib.Algorithms.Lean.MaxFlow.RelabelToFront`.
Imported privately by `CslibFrontier.Algorithms.WordRAM.PushRelabel`.
-/

public section

namespace Cslib.Algorithms.WordRAM.PushRelabel.Internal

open Cslib.WordRAM
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.Network
open Cslib.Algorithms.Lean.MaxFlow.Network.Preflow
open Cslib.Algorithms.Lean.MaxFlow.Network.PushRelabel
open Cslib.Algorithms.Lean.MaxFlow.Network.RelabelToFront
open Cslib.Algorithms.WordRAM.PushRelabel

/-! ### Local discharge and outer-loop helpers -/

section LocalHelpers

private theorem preflow_excess_le (inst : Instance) (f : inst.toNetwork.Preflow)
    (v : Fin inst.n) : (f.excess v).toNat ≤ inst.n * inst.maxCap := by
  have hin : ∑ u : Fin inst.n, (f u v : ℤ) ≤ inst.n * inst.maxCap := by
    simpa using Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) =>
      Int.ofNat_le.mpr ((f.le_cap u v).trans (inst.cap_le_maxCap u v))
  have hout : (0 : ℤ) ≤ ∑ w : Fin inst.n, (f v w : ℤ) :=
    Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  unfold Preflow.excess
  omega

private theorem fits_n_maxCap {inst : Instance} {w : ℕ} (hw : Fits w inst.wordBound) :
    Fits w (inst.n * inst.maxCap) :=
  hw.of_le (by nlinarith [show inst.wordBound =
    4 * inst.n * inst.n + 10 * inst.n + 2 * (inst.n + 1) * inst.maxCap + 16 from rfl])

private theorem min_reg_exec {r : ℕ} {w : ℕ} (c a b : Fin r) (x : Data r) :
    ExecWithin (B := .standard) w (ram[ if a < b then [ c ← a ] else [ c ← b ] ]) x
      (x.set c (min (x.regs a) (x.regs b))) 3 := by
  refine WP.execWithin ?_
  by_cases hlt : x.regs a < x.regs b
  · rw [min_eq_left hlt.le]
    wram_exec [hlt]
    rfl
  · rw [min_eq_right (not_lt.mp hlt)]
    wram_exec [hlt]
    rfl

private theorem outerPot_step_le (n o₁ o₂ p₁ p₂ m₁ m₂ r₁ r₂ do' dr T_br : ℕ)
    (ho : o₁ = do' + o₂) (hp : p₂ ≤ p₁) (hm : m₂ + 1 ≤ m₁) (hr : r₁ = dr + r₂)
    (hT : T_br ≤ 3 + (8 * n + 7) * dr) :
    56 * o₂ + 32 * p₂ + 22 * m₂ + (33 * n + 38) * r₂ +
        (2 + (2 + 56 * do' + 32 * (p₁ - p₂) + (25 * n + 30) * dr + 9 + T_br)) ≤
      56 * o₁ + 32 * p₁ + 22 * m₁ + (33 * n + 38) * r₁ := by
  nlinarith [Nat.sub_add_cancel hp]

private theorem outerPot_init_le (n ops pot meas rel : ℕ)
    (hrel : rel ≤ 2 * n ^ 2) (hpot : pot ≤ 2 * n ^ 3) (hmeas : meas ≤ 2 * n ^ 3)
    (hops : ops ≤ 4 * n ^ 3) :
    56 * ops + 32 * pot + 22 * meas + (33 * n + 38) * rel + 2 ≤
      590 * n ^ 3 + 76 * n ^ 2 + 2 := by
  nlinarith

end LocalHelpers

/-! ### Inner `discharge` lowering -/

section DischargeLowering

private theorem relabelCode_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound)
    {u : Fin inst.n} {s : CAState inst.toNetwork} (hs : CAInv (defaultAdj inst.n) s)
    (hact : s.pr.flow.IsActive u) (hcu : s.cur u = [])
    {x : Data 32} (hx : CtxInv inst x) (hxca : CAMem inst s x.mem)
    (hxu : x.regs rU = u.val) :
    ∃ y, ExecWithin w relabelCode x y (21 * inst.n + 11) ∧
      CAMem inst ⟨s.pr.apply (.relabel u), Function.update s.cur u (defaultAdj inst.n u)⟩ y.mem ∧
      y.regs rRel = 1 ∧ y.regs rCur = 0 ∧ y.regs rHU = (s.pr.apply (.relabel u)).height u ∧
      (∀ a, a ≠ hBase inst.n + u.val → a ≠ cBase inst.n + u.val → y.mem a = x.mem a) := by
  have hfa := fits_addrBound hw
  let h := s.pr.height
  let P (k : ℕ) (z : Data 32) : Prop :=
    z.mem = x.mem ∧
    (∀ v : Fin inst.n, v.val < k → 0 < s.pr.flow.resCap u v → z.regs rMinH ≤ h v) ∧
    (z.regs rMinH = 2 * inst.n ∨
      ∃ v : Fin inst.n, v.val < k ∧ 0 < s.pr.flow.resCap u v ∧ z.regs rMinH = h v)
  wram_exec * [relabelCode]
  wram_loop_count P limit inst.n cost 19
  · intro k hk v₁ m₁ hidx ⟨hmem, hle, hwit⟩
    subst hmem
    let v : Fin inst.n := ⟨k, hk⟩
    have hv : v.val = k := rfl
    have hht_v : x.mem (hBase inst.n + k) = h v := hxca.hheight v
    unfold relabelBody
    wram_call (resCapCodeOf_spec inst hw rIdx (u := u) (v := v) ..) framed [hxu, hidx, hv] with
      v₂ m₂ ⟨hm₂, hrc₂⟩
    · subst hm₂
      wram_exec * [relabelStepTail, hidx, hht_v, hrc₂]
      · rename_i hrc
        wram_simp [P, Data.set_mem]
        refine ⟨fun w hw_lt hrc_w => ?_, Or.inr ⟨v, by simp [v], hrc, rfl⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hw_lt with hw | hweq
        · exact le_trans (Nat.le_of_lt hc) (hle w hw hrc_w)
        · exact (show w = v from Fin.ext hweq) ▸ le_rfl
      all_goals
        wram_simp [P, Data.set_mem]
        refine ⟨fun w hw_lt hrc_w => ?_,
          hwit.imp id fun ⟨w, hlt, hrc_w, heq⟩ => ⟨w, Nat.lt_succ_of_lt hlt, hrc_w, heq⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hw_lt with hlt | hweq
        · exact hle w hlt hrc_w
        · obtain rfl : w = v := Fin.ext hweq
          first | exact Nat.le_of_not_lt hc | exact absurd hrc_w hc
    · struct_frame hx
  · intro v₁ m₁ _ ⟨hmem, hle, hwit⟩
    subst hmem
    have hne : (s.pr.flow.resNbrs u).Nonempty := s.pr.flow.resNbrs_nonempty hact.2.2
    have hm_eq : v₁ rMinH = (s.pr.flow.resNbrs u).inf' hne h := by
      refine le_antisymm
        (Finset.le_inf' hne _ fun w hw => hle w w.isLt (by simpa [Preflow.resNbrs] using hw)) ?_
      rcases hwit with h2n | ⟨w, _, hrc_w, heq⟩
      · obtain ⟨w₀, hw₀⟩ := hne
        have h1 := hle w₀ w₀.isLt (by simpa [Preflow.resNbrs] using hw₀)
        have h2 : h w₀ ≤ 2 * inst.n - 1 := (hs.prInv.height_le w₀).trans (by simp)
        have := inst.s.pos
        omega
      · exact heq ▸ Finset.inf'_le h (by simpa [Preflow.resNbrs] using hrc_w)
    obtain ⟨hs', _⟩ := discharge_relabel_step (adjValid_defaultAdj inst.toNetwork) hs hact hcu
    have hnew_ht : (s.pr.apply (.relabel u)).height u = (s.pr.flow.resNbrs u).inf' hne h + 1 := by
      change s.pr.flow.relabel s.pr.height u u = _
      rw [Preflow.relabel_self]
      simp [Preflow.relabelHeight, hne, h]
    have hnew_le : (s.pr.flow.resNbrs u).inf' hne h + 1 ≤ 2 * inst.n - 1 :=
      hnew_ht ▸ (hs'.prInv.height_le u).trans (by simp)
    wram_exec * [relabelTail, hm_eq]
    wram_simp [Data.set_mem, Data.write_mem, ← hnew_ht]
    exact ⟨hxca.relabel u, fun a ha1 ha2 => by update_simp⟩

private theorem admissibleCode_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound)
    {u v : Fin inst.n} {s : CAState inst.toNetwork} (hs : CAInv (defaultAdj inst.n) s)
    {x : Data 32} (hx : CtxInv inst x) (hxca : CAMem inst s x.mem)
    (hxu : x.regs rU = u.val) (hxcur : x.regs rCur = v.val)
    (hxhu : x.regs rHU = s.pr.height u) :
    ∃ y, ExecWithin w admissibleCode x y 19 ∧
      y.mem = x.mem ∧ y.regs rRc = s.pr.flow.resCap u v ∧
      y.regs rVal2 =
        if 0 < s.pr.flow.resCap u v ∧ s.pr.height u = s.pr.height v + 1 then 1 else 0 := by
  have hfa := fits_addrBound hw
  have hv_le : s.pr.height v ≤ 2 * inst.n - 1 := (hs.prInv.height_le v).trans (by simp)
  refine WP.exists_execWithin ?_
  unfold admissibleCode
  wram_call (resCapCodeOf_spec inst hw rCur (u := u) (v := v)
      (hx := hx) (hxca := hxca) (hxu := hxu) (hxv := hxcur)) framed with
    v₁ m₁ ⟨hm₁, hrc₁⟩
  subst hm₁
  wram_exec * [admissibleTail, hxca.hheight v, hrc₁]
  · rename_i hrc
    exact ⟨by wram_simp, by wram_simp [hrc₁], by simp [hrc, hc]⟩
  · rename_i hrc
    exact ⟨by wram_simp, by wram_simp [hrc₁], by simp [hrc, hc]⟩
  · exact ⟨by wram_simp, by wram_simp [hrc₁], by simp [hc]⟩

private theorem pushBody_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound)
    {u v : Fin inst.n} {s : CAState inst.toNetwork}
    (hact : s.pr.flow.IsActive u)
    (hadm : 0 < s.pr.flow.resCap u v ∧ s.pr.height u = s.pr.height v + 1)
    {x : Data 32} (hx : CtxInv inst x) (hxca : CAMem inst s x.mem)
    (hxu : x.regs rU = u.val) (hxcur : x.regs rCur = v.val)
    (hxex : x.regs rEx = (s.pr.flow.excess u).toNat)
    (hxrc : x.regs rRc = s.pr.flow.resCap u v) :
    ∃ y, ExecWithin w pushBody x y 28 ∧
      CAMem inst ⟨s.pr.apply (.push u v), s.cur⟩ y.mem ∧
      y.regs rEx = ((s.pr.apply (.push u v)).flow.excess u).toNat ∧
      (∀ a, a < fBase inst.n ∨ hBase inst.n ≤ a → y.mem a = x.mem a) := by
  have hfa := fits_addrBound hw
  have h2mc := fits_two_maxCap hw
  have hnmc := fits_n_maxCap hw
  have huv_sq := List.mul_add_lt_sq u.isLt v.isLt
  have hvu_sq := List.mul_add_lt_sq v.isLt u.isLt
  have huv : u ≠ v := (⟨hact, hadm.1, hadm.2⟩ : s.pr.flow.CanPush s.pr.height u v).ne
  let δ := s.pr.flow.pushAmount u v
  let rev := min δ (s.pr.flow v u)
  have hδ_le_2mc : δ ≤ 2 * inst.maxCap :=
    (min_le_right _ _).trans (resCap_le_two_maxCap inst s.pr.flow u v)
  have hfvu_le : s.pr.flow v u ≤ inst.maxCap :=
    (s.pr.flow.le_cap v u).trans (inst.cap_le_maxCap v u)
  have hnew_fuv : s.pr.flow u v + (δ - rev) = (s.pr.flow.push u v) u v := by
    change _ = Preflow.pushFun s.pr.flow u v δ u v
    simp [Preflow.pushFun, rev]
  have hnew_fvu : s.pr.flow v u - rev = (s.pr.flow.push u v) v u := by
    change _ = Preflow.pushFun s.pr.flow u v δ v u
    simp [Preflow.pushFun, huv, huv.symm, rev]
  have hexu_new : (s.pr.flow.excess u).toNat - δ = ((s.pr.flow.push u v).excess u).toNat := by
    have := s.pr.flow.excess_nonneg hact.1
    have := s.pr.flow.excess_push_self huv
    omega
  have hfuv_new_le : s.pr.flow u v + (δ - rev) ≤ inst.maxCap :=
    hnew_fuv.symm ▸ ((s.pr.flow.push u v).le_cap u v).trans (inst.cap_le_maxCap u v)
  have hexu_le := preflow_excess_le inst s.pr.flow u
  have hfl_uv_push :
      Function.update x.mem (fBase inst.n + (v.val * inst.n + u.val))
        ((s.pr.flow.push u v).toFun v u) (fBase inst.n + (u.val * inst.n + v.val)) =
        s.pr.flow u v := by
    update_simp using hxca.hflow u v
  set m₁ := Function.update (Function.update (Function.update x.mem
      (fBase inst.n + (v.val * inst.n + u.val)) (s.pr.flow.push u v v u))
      (fBase inst.n + (u.val * inst.n + v.val)) (s.pr.flow.push u v u v))
      (eBase inst.n + u.val) ((s.pr.flow.push u v).excess u).toNat
  have hm1_ex : ∀ w : Fin inst.n, w ≠ inst.s → w ≠ v →
      m₁ (eBase inst.n + w.val) = ((s.pr.flow.push u v).excess w).toNat := fun w hw_ne hwv => by
    rcases eq_or_ne w u with rfl | hwu
    · update_simp
    · update_simp
      rw [hxca.hexcess w hw_ne]
      exact congrArg Int.toNat (s.pr.flow.excess_push_of_ne hwu hwv).symm
  have hmin_delta : ExecWithin w pushDeltaCode x (x.set rDelta δ) 3 := by
    simpa [pushDeltaCode, hxex, hxrc,
      show min (s.pr.flow.excess u).toNat (s.pr.flow.resCap u v) = δ from rfl] using
      min_reg_exec (w := w) rDelta rEx rRc x
  refine WP.exists_execWithin ?_
  unfold pushBody
  refine WP.seq ?_
  unfold pushPart1
  wram_call hmin_delta
  wram_exec * [pushMid1, hxca.hflow v u]
  unfold pushRevCode
  wram_call (min_reg_exec (w := w) rRev rDelta rVal _)
  wram_exec * [pushMid2, show min δ (s.pr.flow v u) = rev from rfl, hfl_uv_push,
    show rev ≤ s.pr.flow v u from min_le_right _ _, show rev ≤ δ from min_le_left _ _,
    show δ ≤ (s.pr.flow.excess u).toNat from min_le_left _ _, hnew_fvu, hnew_fuv, hexu_new]
  · by_cases hvs : v = inst.s
    · wram_exec * [pushTail, (congrArg Fin.val hvs).symm]
      obtain ⟨hca, hframe⟩ := hxca.push u v (fun _ _ => rfl) fun w hw =>
        hm1_ex w hw (fun h => hw (h.trans hvs))
      wram_simp [Data.set_mem, Data.write_mem]
      rw [hfl_uv_push, hnew_fuv]
      exact ⟨hca, rfl, hframe⟩
    · have hexv_new : (s.pr.flow.excess v).toNat + δ = ((s.pr.flow.push u v).excess v).toNat := by
        have := s.pr.flow.excess_nonneg hvs
        have := s.pr.flow.excess_push_target huv
        omega
      have := preflow_excess_le inst (s.pr.flow.push u v) v
      wram_exec * [pushTail, show v.val ≠ inst.s.val from fun h => hvs (Fin.ext h),
        hfl_uv_push, hnew_fuv, hxca.hexcess v hvs, hexv_new]
      obtain ⟨hca, hframe⟩ := hxca.push u v
        (mem := Function.update m₁ (eBase inst.n + v.val) ((s.pr.flow.push u v).excess v).toNat)
        (fun a ha => Function.update_of_ne (by
          have := v.isLt
          wram_omega) _ _)
        fun w hw => by
          by_cases hwv : w = v
          · subst hwv
            exact Function.update_self _ _ _
          · rw [Function.update_of_ne (fun h => hwv (Fin.ext (by omega)))]
            exact hm1_ex w hw hwv
      wram_simp [Data.set_mem, Data.write_mem]
      rw [hfl_uv_push, hnew_fuv]
      exact ⟨hca, rfl, hframe⟩
  · simp only [Data.set_mem, Data.write_mem]
    rw [hfl_uv_push]
    fits

private theorem advanceCode_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound)
    {u : Fin inst.n} {k : ℕ} (hk : k < inst.n) {s : CAState inst.toNetwork}
    {x : Data 32} (hx : CtxInv inst x) (hxca : CAMem inst s x.mem)
    (hxu : x.regs rU = u.val) (hxcur : x.regs rCur = k) :
    let vs := (List.finRange inst.n).drop (k + 1)
    let s' : CAState inst.toNetwork := ⟨s.pr, Function.update s.cur u vs⟩
    ∃ y, ExecWithin w advanceCode x y 3 ∧ CAMem inst s' y.mem ∧ y.regs rCur = k + 1 ∧
      (∀ a, a ≠ cBase inst.n + u.val → y.mem a = x.mem a) := by
  have hfa := fits_addrBound hw
  wram_exec * [advanceCode]
  exact ⟨hxca.update_cur u hk, by wram_simp, fun a ha => Data.write_mem_of_ne ha _⟩

open scoped Classical in
private noncomputable def dischargePot (inst : Instance) (u : Fin inst.n) (y : Data 32) : ℕ :=
  if h : ∃ s : CAState inst.toNetwork, CAInv (defaultAdj inst.n) s ∧ CAMem inst s y.mem then
    let s := Classical.choose h
    let d := discharge (defaultAdj inst.n) id u s
    56 * d.ops.length +
      32 * (curPotential (defaultAdj inst.n) s - curPotential (defaultAdj inst.n) d.ca) +
      (25 * inst.n + 30) * s.pr.numRelabels d.ops
  else 0

private theorem dischargePot_eq (inst : Instance) (u : Fin inst.n) {s : CAState inst.toNetwork}
    (hs : CAInv (defaultAdj inst.n) s) {y : Data 32} (hca : CAMem inst s y.mem) :
    let d := discharge (defaultAdj inst.n) id u s
    dischargePot inst u y =
      56 * d.ops.length +
        32 * (curPotential (defaultAdj inst.n) s - curPotential (defaultAdj inst.n) d.ca) +
        (25 * inst.n + 30) * s.pr.numRelabels d.ops := by
  have h : ∃ s' : CAState inst.toNetwork, CAInv (defaultAdj inst.n) s' ∧ CAMem inst s' y.mem :=
    ⟨s, hs, hca⟩
  simp only [dischargePot, dite_eq_left h, caMem_unique (Classical.choose_spec h).2 hca]

private theorem dischargeCode_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound)
    {u : Fin inst.n} (hus : u ≠ inst.s) (hut : u ≠ inst.t)
    {s₀ : CAState inst.toNetwork} (hs₀ : CAInv (defaultAdj inst.n) s₀)
    {x : Data 32} (hx : CtxInv inst x) (hxca : CAMem inst s₀ x.mem)
    (hxu : x.regs rU = u.val) :
    let d₀ := discharge (defaultAdj inst.n) id u s₀
    ∃ y, ExecWithin w dischargeCode x y
        (56 * d₀.ops.length +
          32 * (curPotential (defaultAdj inst.n) s₀ - curPotential (defaultAdj inst.n) d₀.ca) +
          (25 * inst.n + 30) * s₀.pr.numRelabels d₀.ops + 9) ∧
      CAMem inst d₀.ca y.mem ∧
      y.regs rRel = (if d₀.relabeled then 1 else 0) ∧
      (∀ a, a < fBase inst.n ∨ oBase inst.n ≤ a → y.mem a = x.mem a) := by
  intro d₀
  have hfa := fits_addrBound hw
  have hadj := adjValid_defaultAdj inst.toNetwork
  have hu_lt := u.isLt
  obtain ⟨k₀, hk₀, hkm₀, hdrop₀⟩ := hxca.hcur u
  let I' (y : Data 32) : Prop :=
    (∀ a, a < fBase inst.n ∨ oBase inst.n ≤ a → y.mem a = x.mem a) ∧
    ∃ (s : CAState inst.toNetwork) (k : ℕ) (bRel : Bool),
      CAInv (defaultAdj inst.n) s ∧ CAMem inst s y.mem ∧
      y.regs rEx = (s.pr.flow.excess u).toNat ∧
      y.regs rHU = s.pr.height u ∧
      k ≤ inst.n ∧ y.regs rCur = k ∧ s.cur u = (List.finRange inst.n).drop k ∧
      y.regs rRel = (if bRel then 1 else 0) ∧
      (discharge (defaultAdj inst.n) id u s).ca = d₀.ca ∧
      (bRel || (discharge (defaultAdj inst.n) id u s).relabeled) = d₀.relabeled
  wram_exec * [dischargeCode, dischargeInit, hxca.hexcess u hus, hxca.hheight u, hkm₀]
  wram_loop_potential I' potential (dischargePot inst u) [hx.hzero]
  · exact ⟨s₀, k₀, false, hs₀, hxca, rfl, rfl, hk₀, rfl, hdrop₀, rfl, rfl, by simp [d₀]⟩
  · intro v m
      ⟨hytop, s, k, bRel, hs, hyca, hyex, hyhu, hk_le, hycur, hdrop, hyrel, hdca, hrel_eq⟩ hc
    have hpot_y {y : Data 32} (hy : y.mem = m) := dischargePot_eq inst u hs (hy.symm ▸ hyca)
    have hact : s.pr.flow.IsActive u := ⟨hus, hut, by omega⟩
    by_cases hkn : k = inst.n
    · have hcur_nil : s.cur u = [] := by rw [hdrop, hkn, List.drop_of_length_le (by simp)]
      wram_exec * [dischargeBody, hycur, hkn]
      wram_call (relabelCode_spec inst hw hs hact hcur_nil ..) framed [hxu] with
        v₁ m₁ ⟨hzca, hzrel, hzcur, hzhu, hzmem⟩
      · obtain ⟨hs', hd_eq⟩ := discharge_relabel_step hadj hs hact hcur_nil
        set s' : CAState inst.toNetwork :=
          ⟨s.pr.apply (.relabel u), Function.update s.cur u (defaultAdj inst.n u)⟩
        have hpot_step := curPotential_relabel_step hadj hs hact hcur_nil
        refine ⟨⟨fun a ha => (hzmem a (by wram_omega) (by wram_omega)).trans (hytop a ha),
            s', 0, true, hs', hzca, hyex, hzhu, Nat.zero_le _, hzcur,
            by simp [s', defaultAdj], hzrel,
            (congrArg DischargeOutput.ca hd_eq).symm.trans hdca,
            by simpa [congrArg DischargeOutput.relabeled hd_eq] using hrel_eq⟩, ?_⟩
        rw [hpot_y (Data.havoc_mem ..),
          dischargePot_eq inst u hs' ((Data.havoc_mem ..).symm ▸ hzca), hd_eq,
          State.numRelabels_cons]
        dsimp only [s', Op.IsRelabel] at hpot_step ⊢
        simp only [↓reduceIte, List.length_cons, Nat.mul_add, Nat.mul_one]
        omega
      · struct_frame hx
    · have hk_lt : k < inst.n := by omega
      let wv : Fin inst.n := ⟨k, hk_lt⟩
      have hwv : wv.val = k := rfl
      have hcur_cons : s.cur u = wv :: (List.finRange inst.n).drop (k + 1) :=
        hdrop ▸ Cslib.ForMathlib.List.drop_finRange_eq_cons hk_lt
      wram_exec * [dischargeBody, dischargeElse, hycur, hkn]
      wram_call (admissibleCode_spec inst hw hs (u := u) (v := wv) ..) framed
        [hxu, hycur, hyhu, hwv] with v₁ m₁ ⟨hmem₁, hrc₁, hv2₁⟩
      · subst hmem₁
        by_cases hadm : 0 < s.pr.flow.resCap u wv ∧ s.pr.height u = s.pr.height wv + 1
        · wram_exec * [hv2₁, hadm]
          wram_call (pushBody_spec inst hw hact hadm ..) framed [hxu, hycur, hyex, hrc₁, hwv]
            with v₂ m₂ ⟨hzca, hzex, hztop⟩
          · obtain ⟨hs', hd_eq⟩ := discharge_push_step hadj hs hact hcur_cons hadm
            set s' : CAState inst.toNetwork := ⟨s.pr.apply (.push u wv), s.cur⟩
            refine ⟨⟨fun a ha => (hztop a (ha.imp id (by wram_omega))).trans (hytop a ha),
                s', k, bRel, hs', hzca, hzex, hyhu, hk_le, rfl, hdrop, hyrel,
                (congrArg DischargeOutput.ca hd_eq).symm.trans hdca,
                by rw [← congrArg DischargeOutput.relabeled hd_eq, hrel_eq]⟩, ?_⟩
            rw [hpot_y (Data.havoc_mem ..),
              dischargePot_eq inst u hs' ((Data.havoc_mem ..).symm ▸ hzca), hd_eq,
              State.numRelabels_cons, curPotential_push_step]
            dsimp only [s', Op.IsRelabel]
            simp only [↓reduceIte, Nat.zero_add, List.length_cons]
            omega
          · struct_frame hx
        · wram_exec * [hv2₁, hadm]
          wram_call (advanceCode_spec inst hw hk_lt ..) framed [hxu, hycur] with
            v₂ m₂ ⟨hzca, hzcur, hzmem⟩
          · obtain ⟨hs', hd_eq⟩ := discharge_advance_step hadj hs hact hcur_cons hadm
            set s' : CAState inst.toNetwork :=
              ⟨s.pr, Function.update s.cur u ((List.finRange inst.n).drop (k + 1))⟩
            have hpot_step := curPotential_advance_step (defaultAdj inst.n) hus hut hcur_cons
            have hpot_d' := (discharge_spec hadj (norm := id) (fun _ => rfl) u hs').curPotential_le
            refine ⟨⟨fun a ha => (hzmem a (by wram_omega)).trans (hytop a ha),
                s', k + 1, bRel, hs', hzca, hyex, hyhu, hk_lt, hzcur, by simp [s'], hyrel,
                (congrArg DischargeOutput.ca hd_eq).symm.trans hdca,
                by rw [← congrArg DischargeOutput.relabeled hd_eq, hrel_eq]⟩, ?_⟩
            rw [hpot_y (Data.havoc_mem ..),
              dischargePot_eq inst u hs' ((Data.havoc_mem ..).symm ▸ hzca), hd_eq]
            dsimp only [s'] at hpot_step hpot_d' ⊢
            omega
          · struct_frame hx
          · rfl
      · struct_frame hx
  · intro v m ⟨hytop, s_end, _, bRel, _, hyca, hyex, _, _, _, _, hyrel, hca_eq, hrel⟩ hstop
    have hnot_act : ¬s_end.pr.flow.IsActive u := fun ha => by
      have := ha.2.2
      omega
    have hd_end := discharge_eq_of_not_isActive (adj := defaultAdj inst.n) id hnot_act
    exact ⟨by rw [dischargePot_eq inst u hs₀ (by wram_simp [hxca])],
      (hca_eq.symm.trans (congrArg DischargeOutput.ca hd_end)).symm ▸ hyca,
      by rw [hyrel, show bRel = d₀.relabeled by simpa [hd_end] using hrel], hytop⟩

end DischargeLowering

/-! ### Outer relabel-to-front loop lowering -/

section OuterLowering

private theorem shiftOrderCode_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound)
    {u : Fin inst.n} {done rest : List (Fin inst.n)}
    (hlen : (done ++ u :: rest).length = inst.n - 2)
    {x : Data 32} (hx : CtxInv inst x)
    (hxord : OrderMem inst done (u :: rest) x) (hxu : x.regs rU = u.val) :
    ∃ y, ExecWithin w shiftOrderCode x y (8 * inst.n + 6) ∧
      OrderMem inst [u] (done ++ rest) y ∧
      (∀ a, a < oBase inst.n → y.mem a = x.mem a) := by
  have hfa := fits_addrBound hw
  have hpos_lt : done.length < inst.n - 2 := by
    rw [← hlen, List.length_append, List.length_cons]
    omega
  let ord := done ++ u :: rest
  let ord' := [u] ++ (done ++ rest)
  have hord_len : ord.length = inst.n - 2 := hlen
  have hord'_len : ord'.length = inst.n - 2 := by
    simp only [ord', List.singleton_append, List.length_cons, List.length_append]
    rw [List.length_append, List.length_cons] at hlen
    omega
  have hord'_shift : ∀ (j : ℕ) (hj : j < done.length) (hj' : j + 1 < ord'.length)
      (hjo : j < ord.length), ord'[j + 1]'hj' = ord[j]'hjo := fun j hj _ _ => by
    simp [ord, ord', List.getElem_append_left hj]
  have hord'_hi : ∀ (j : ℕ) (hj : j < ord'.length) (hjo : j < ord.length),
      done.length < j → ord'[j]'hj = ord[j]'hjo := fun j hj hjo hgt => by
    have hj1 : j = (j - 1) + 1 := by omega
    simp only [ord', ord, List.singleton_append]
    rw [getElem_congr_idx hj1, List.getElem_cons_succ,
      List.getElem_append_right (by omega), List.getElem_append_right (by omega),
      getElem_congr_idx (show j - done.length = (j - 1 - done.length) + 1 by omega),
      List.getElem_cons_succ]
  let P (y : Data 32) : Prop :=
    y.regs rIdx ≤ done.length ∧
    (∀ a < oBase inst.n, y.mem a = x.mem a) ∧
    (∀ (j : ℕ) (hj : j < ord.length), j < y.regs rIdx →
      y.mem (oBase inst.n + j) = (ord[j]'hj).val) ∧
    (∀ (j : ℕ) (hj : j < ord'.length), y.regs rIdx < j →
      y.mem (oBase inst.n + j) = (ord'[j]'hj).val)
  wram_exec * [shiftOrderCode, hxord.hrPos]
  wram_loop_invariant P measure (fun y => y.regs rIdx) cost 6 [hx.hzero]
  · exact ⟨le_rfl, fun j hj _ => hxord.hmem j hj,
      fun j hj hgt => (hxord.hmem j (by omega)).trans
        (congrArg Fin.val (hord'_hi j hj (by omega) hgt).symm)⟩
  · intro v m ⟨hyidx, hylow, hypref, hysuf⟩ hc
    set k := v rIdx
    have hread : m (oBase inst.n + (k - 1)) = (ord[k - 1]'(by omega)).val :=
      hypref (k - 1) (by omega) (by omega)
    wram_exec * [shiftOrderBody, hread]
    wram_simp [P]
    refine ⟨⟨by omega, fun a ha => by update_simp using hylow a ha,
      fun j hj hjk => by update_simp using hypref j hj (by omega), fun j hj hjk => ?_⟩, by omega⟩
    by_cases heq : j = k
    · subst heq
      update_simp
      rw [hread]
      simpa [show k - 1 + 1 = k by omega] using
        congrArg Fin.val (hord'_shift (k - 1) (by omega) (by omega) (by omega)).symm
    · update_simp using hysuf j hj (by omega)
  · intro v m ⟨_, hylow, _, hysuf⟩ hstop
    have hk0 : v rIdx = 0 := by omega
    wram_exec * [shiftOrderTail]
    refine ⟨
      { hrPos := by wram_simp [List.length_singleton]
        hlen := hord'_len
        hmem := fun i hi => by
          rcases Nat.eq_zero_or_pos i with rfl | hipos
          · update_simp
          · update_simp using hysuf i hi (by omega) },
      fun a ha => by update_simp using hylow a ha⟩

open scoped Classical in
private noncomputable def outerPot (inst : Instance) (y : Data 32) : ℕ :=
  if h : ∃ st : RTFState inst.toNetwork, RTFMem inst st y then
    let st := Classical.choose h
    let r := rtfLoop (defaultAdj inst.n) id id (rtfFuel (Fin inst.n)) st
    56 * r.1.length + 32 * curPotential (defaultAdj inst.n) st.ca +
      22 * rtfMeasure (Fin inst.n) st + (33 * inst.n + 38) * st.ca.pr.numRelabels r.1
  else 0

private theorem outerPot_eq (inst : Instance) {st : RTFState inst.toNetwork} {y : Data 32}
    (hmem : RTFMem inst st y) :
    let r := rtfLoop (defaultAdj inst.n) id id (rtfFuel (Fin inst.n)) st
    outerPot inst y =
      56 * r.1.length + 32 * curPotential (defaultAdj inst.n) st.ca +
        22 * rtfMeasure (Fin inst.n) st + (33 * inst.n + 38) * st.ca.pr.numRelabels r.1 := by
  have h : ∃ st' : RTFState inst.toNetwork, RTFMem inst st' y := ⟨st, hmem⟩
  simp only [outerPot, dite_eq_left h, rtfMem_unique (Classical.choose_spec h) hmem]

theorem outerCode_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound)
    (hst : inst.s ≠ inst.t) {x : Data 32} (hx : CtxInv inst x)
    (hxrtf : RTFMem inst (initRTF inst) x) :
    ∃ y, ExecWithin w outerCode x y (590 * inst.n ^ 3 + 76 * inst.n ^ 2 + 2) ∧
      CAInv (defaultAdj inst.n) (runRTF inst).2.ca ∧
      (∀ v : Fin inst.n, ¬ (runRTF inst).2.ca.pr.flow.IsActive v) ∧
      CAMem inst (runRTF inst).2.ca y.mem ∧
      (∀ a < fBase inst.n, y.mem a = x.mem a) := by
  have hfa := fits_addrBound hw
  have hadj := adjValid_defaultAdj inst.toNetwork
  set st₀ := initRTF inst
  set r₀ := runRTF inst
  let I (y : Data 32) : Prop :=
    (∀ a < fBase inst.n, y.mem a = x.mem a) ∧
    ∃ st : RTFState inst.toNetwork,
      RTFMem inst st y ∧
      (rtfLoop (defaultAdj inst.n) id id (rtfFuel (Fin inst.n)) st).2.ca = r₀.2.ca
  refine WP.exists_execWithin ?_
  unfold outerCode
  wram_loop_potential I potential (outerPot inst) [hx.hrLim, ite_eq_right hst]
  · exact ⟨st₀, hxrtf, rfl⟩
  · intro v m ⟨hylow, st, hst_mem, hr_eq⟩ hc
    have hpot_y := outerPot_eq inst hst_mem
    have hpos_eq : v rPos = st.done.length := (by wram_simp : v rPos = _).trans hst_mem.hord.hrPos
    obtain ⟨u, rest, htodo⟩ : ∃ u rest, st.todo = u :: rest :=
      List.exists_cons_of_ne_nil fun hnil => by
        have := hst_mem.hord.hlen
        rw [hnil, List.append_nil] at this
        omega
    have hu_ne := (htodo ▸ hst_mem.hinv.mem_iff u).mp (List.mem_append_right _ List.mem_cons_self)
    have hu_addr : m (oBase inst.n + st.done.length) = u.val := by
      simpa [Data.havoc_mem, htodo] using hst_mem.hord.hmem st.done.length (by simp [htodo])
    wram_exec * [outerBody, hpos_eq, hu_addr]
    wram_call (dischargeCode_spec inst hw hu_ne.1 hu_ne.2 hst_mem.hinv.caInv
      (by struct_frame hx) hst_mem.hca (by wram_simp)) framed with v₁ m₁ ⟨hdca, hdrel, hdtop⟩
    set d := discharge (defaultAdj inst.n) id u st.ca
    have hm₁_ord : ∀ (i : ℕ) (hi : i < (st.done ++ u :: rest).length),
        m₁ (oBase inst.n + i) = ((st.done ++ u :: rest)[i]'hi).val := fun i hi => by
      have hm := (htodo ▸ hst_mem.hord).hmem i hi
      rw [Data.havoc_mem] at hm
      exact (hdtop _ (Or.inr (by omega))).trans hm
    obtain ⟨hinv', hmeas', hr1, hr2⟩ := rtfLoop_step hadj hst_mem.hinv htodo hst
    set st' : RTFState inst.toNetwork :=
      if d.relabeled then { ca := d.ca, done := [u], todo := st.done ++ rest }
      else { ca := d.ca, done := st.done ++ [u], todo := rest }
    have hrca := congrArg RTFState.ca hr2
    have hd := discharge_spec hadj (norm := id) (fun _ => rfl) u hst_mem.hinv.caInv
    have hst'_ca : st'.ca = d.ca := by cases h : d.relabeled <;> simp [st', h]
    have hpot_z_step : ∀ (z : Data 32) (T_br : ℕ), RTFMem inst st' z →
        T_br ≤ (if d.relabeled then 8 * inst.n + 7 else 3) →
        outerPot inst z +
          (2 + (2 + 56 * d.ops.length +
            32 * (curPotential (defaultAdj inst.n) st.ca - curPotential (defaultAdj inst.n) d.ca) +
            (25 * inst.n + 30) * st.ca.pr.numRelabels d.ops + 9 + T_br)) ≤
          outerPot inst (Data.havoc outerBody x v m) := by
      intro z T_br hz_mem hTbr
      rw [hpot_y, outerPot_eq inst hz_mem, ← hst'_ca]
      have hnr1 :
          st.ca.pr.numRelabels (rtfLoop (defaultAdj inst.n) id id (rtfFuel (Fin inst.n)) st).1 =
            st.ca.pr.numRelabels d.ops + st'.ca.pr.numRelabels
              (rtfLoop (defaultAdj inst.n) id id (rtfFuel (Fin inst.n)) st').1 := by
        rw [hr1, State.numRelabels_append, ← hd.pr_eq_run, hst'_ca]
      have hbr_rel : T_br ≤ 3 + (8 * inst.n + 7) * st.ca.pr.numRelabels d.ops := by
        cases hrel : d.relabeled <;> simp only [hrel, Bool.false_eq_true, ↓reduceIte] at hTbr
        · omega
        · have := Nat.le_mul_of_pos_right (8 * inst.n + 7)
            (show 0 < st.ca.pr.numRelabels d.ops from hd.relabeled_iff.mp hrel)
          omega
      exact outerPot_step_le inst.n _ _ _ _ _ _ _ _ _ _ _
        (by rw [hr1, List.length_append]) (hst'_ca ▸ hd.curPotential_le) hmeas' hnr1 hbr_rel
    cases hrel : d.relabeled
    · wram_exec * [outerBranch, hdrel, hrel, hpos_eq]
      suffices hz_mem : RTFMem inst st' _ by
        have hbound := hpot_z_step _ 3 hz_mem (by simp [hrel])
        exact ⟨⟨fun a ha => by update_simp using (hdtop a (Or.inl ha)).trans (hylow a ha),
          st', hz_mem, hrca.symm.trans hr_eq⟩, by omega⟩
      refine ⟨hinv', by simpa [st', hrel, Data.set_mem, Data.havoc_mem] using hdca, ?_⟩
      simpa only [st', hrel, Bool.false_eq_true, ↓reduceIte] using
        (⟨by simp [List.length_append],
          by
            have := (htodo ▸ hst_mem.hord).hlen
            simp at this ⊢
            omega,
          fun i hi => by
            simpa only [Data.set_mem, Data.havoc_mem, List.append_assoc,
              List.singleton_append] using hm₁_ord i (by simpa [List.append_assoc] using hi)⟩ :
          OrderMem inst (st.done ++ [u]) rest _)
    · wram_exec * [outerBranch, hdrel, hrel]
      wram_call (shiftOrderCode_spec inst hw (htodo ▸ hst_mem.hord.hlen) ..) framed with
        v₂ m₂ ⟨hzord, hzlow⟩
      · suffices hz_mem : RTFMem inst st' _ by
          have hbound := hpot_z_step _ (8 * inst.n + 7) hz_mem (by simp [hrel])
          exact ⟨⟨fun a ha =>
              ((hzlow a (by wram_omega)).trans (hdtop a (Or.inl ha))).trans (hylow a ha),
            st', hz_mem, hrca.symm.trans hr_eq⟩, by omega⟩
        exact ⟨hinv',
          by simpa [st', hrel, Data.havoc_mem] using hdca.of_mem_eq fun a _ ha2 => hzlow a ha2,
          by simpa [st', hrel] using hzord⟩
      · struct_frame hx
      · exact ⟨by wram_simp [hpos_eq], htodo ▸ hst_mem.hord.hlen,
          fun i hi => (Data.havoc_mem ..).symm ▸ hm₁_ord i hi⟩
  · intro v m ⟨hylow, st_end, hst_end_mem, hr_end_eq⟩ hstop
    have htodo_nil : st_end.todo = [] := by
      have h1 := hst_end_mem.hord.hlen
      have h2 : v rPos = st_end.done.length :=
        (by wram_simp : v rPos = _).trans hst_end_mem.hord.hrPos
      rw [List.length_append] at h1
      exact List.eq_nil_of_length_eq_zero (by omega)
    have hca_eq : st_end.ca = r₀.2.ca := by
      simpa [htodo_nil, rtfLoop.eq_def] using hr_end_eq
    obtain ⟨_, _, _, _, hrel_le, _, _, hops_le, _⟩ :=
      relabelToFrontDense_correct (N := inst.toNetwork) hst
    have hbound : outerPot inst x + 2 ≤ 590 * inst.n ^ 3 + 76 * inst.n ^ 2 + 2 := by
      rw [outerPot_eq inst hxrtf,
        show r₀.1 = inst.out.ops from
          congrArg RelabelToFrontOutput.ops (out_eq_ofState inst hst).symm,
        show st₀.ca.pr = PushRelabel.init inst.toNetwork from rfl]
      exact outerPot_init_le inst.n _ _ _ _ hrel_le
        (by
          simpa [st₀, initRTF, RTFState.init, Fintype.card_fin] using
            curPotential_init_le_of_nodup (N := inst.toNetwork) (adj := defaultAdj inst.n)
              (fun _ => List.nodup_finRange inst.n))
        (by
          simpa [Fintype.card_fin] using rtfMeasure_init_le (N := inst.toNetwork)
            (defaultAdj inst.n) (nodup_nonTermFin inst.toNetwork)
            (mem_nonTermFin inst.toNetwork) hst)
        hops_le
    have hnot_act : ∀ v : Fin inst.n, ¬ r₀.2.ca.pr.flow.IsActive v := fun v hv =>
      hst_end_mem.hinv.done_inactive v
        (by simpa [htodo_nil] using (hst_end_mem.hinv.mem_iff v).mpr ⟨hv.1, hv.2.1⟩) (hca_eq ▸ hv)
    exact ⟨by omega, hca_eq ▸ hst_end_mem.hinv.caInv, hnot_act,
      hca_eq ▸ (by simpa only [Data.havoc_mem] using hst_end_mem.hca), hylow⟩

end OuterLowering

end Cslib.Algorithms.WordRAM.PushRelabel.Internal
