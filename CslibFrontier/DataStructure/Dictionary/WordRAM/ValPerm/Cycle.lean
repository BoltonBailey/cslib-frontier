/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ValPerm.Basic
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.ValPerm.OpenPath

/-!
# Pass 2 of Two-Pass Value Permutation: Cycle Resolution and Top-Level Framed Triple

Certifies `ValPerm.cyclePhaseProg`, the second loop of `twoPassValPermProg`, and assembles the
full framed correctness-and-cost triple `twoPassValPermProg_framedTriple` by composing the initial
`done`-bitmap clear (`fillConstProg`), Pass 1 (`ValPerm.openPhase_spec`), and Pass 2.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.twoPassValPermProg_framedTriple`: framed triple with
  cost `a.doneWords + 5 * a.len * (cR + cW) + 44 * a.len`, frame `a.doneReg ∪ sR`, and exact
  `TwoPassValPermPre` witness for `twoPassValPermProg`.

## Implementation notes

* **Potential function:** `cycleRank st t = 2 * (a.len - st.k) + #undone - [st.mode = 1] ≤ 3 * len`.
  Entering a cycle from `mode = 0` drops the rank by `1` (turning on the `-1` indicator);
  stepping along a cycle marks `pending` done (`#undone` drops by `1`); closing a cycle marks
  `pending` done, increments `k` (dropping `2 * (a.len - st.k)` by `2`), and resets `mode := 0`
  (net drop `2`).
* **Buffered rotation:** Because Pass 1 leaves only disjoint directed cycles undone, each cycle is
  rotated in place by buffering `oV k` in `st.saved` before overwriting `nV pending`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open ValPerm

section CycleInternals

private structure CycleInv (w : ℕ) (a : ValPermArrays)
    (nF pF : Fin a.len → Option (Fin a.len)) (s₀ : Memory.State) (sR : Set ℕ)
    (Inv : Memory.State → Prop) (oV nV : Fin a.len → Memory.State → ℕ)
    (st : CycleState) (t : Memory.State) : Prop where
  fr : t.frontier = s₀.frontier
  wf : Memory.WellFormed w t
  inv : Inv t
  mod : Memory.Modifies (a.doneReg ∪ sR) s₀ t
  mode_le : st.mode ≤ 1
  k_le : st.k ≤ a.len
  sinks_done : ∀ i : Fin a.len, nF i = none → readPacked a.doneBase 1 w t.mem i.val = 1
  nV_done : ∀ i : Fin a.len, readPacked a.doneBase 1 w t.mem i.val = 1 → nV i t = oV i s₀
  oV_undone : ∀ i : Fin a.len, (st.mode = 1 → i.val ≠ st.pending) →
    readPacked a.doneBase 1 w t.mem i.val = 0 → oV i t = oV i s₀
  lt_k_done : ∀ i : Fin a.len, i.val < st.k → readPacked a.doneBase 1 w t.mem i.val = 1
  mode0 : st.mode = 0 → ∀ i j : Fin a.len, nF i = some j →
    (readPacked a.doneBase 1 w t.mem i.val = 1 ↔ readPacked a.doneBase 1 w t.mem j.val = 1)
  mode1 : st.mode = 1 → st.k < a.len ∧ ∃ startFin pendingFin curFin : Fin a.len,
    startFin.val = st.start ∧ startFin.val = st.k ∧ pendingFin.val = st.pending ∧
    curFin.val = st.cur ∧ readPacked a.doneBase 1 w t.mem pendingFin.val = 0 ∧
    nF pendingFin = some curFin ∧ st.saved = oV pendingFin s₀ ∧
    (startFin ≠ pendingFin → readPacked a.doneBase 1 w t.mem startFin.val = 1 ∧
      ∃ p : Fin a.len, nF p = some pendingFin ∧ readPacked a.doneBase 1 w t.mem p.val = 1) ∧
    (∀ i j : Fin a.len, nF i = some j →
      (readPacked a.doneBase 1 w t.mem i.val = 1 →
        j = pendingFin ∨ readPacked a.doneBase 1 w t.mem j.val = 1) ∧
      (readPacked a.doneBase 1 w t.mem j.val = 1 →
        j = startFin ∨ readPacked a.doneBase 1 w t.mem i.val = 1))

private def cycleRank (a : ValPermArrays) (w : ℕ) (st : CycleState) (t : Memory.State) : ℕ :=
  2 * (a.len - st.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t.mem i.val)) -
    (if st.mode = 1 then 1 else 0)

private def cycleWriteProg {Env : Type} (wN : (Env × ℕ) × ℕ → Memory.Prog Unit)
    (a : ValPermArrays) (env : Env) (pending saved : ℕ) : Memory.Prog Unit := do
  wN ((env, pending), saved)
  writePackedGenProg ((((a.doneBase, 0), (1, a.w)), pending), 1)

private structure CycleWriteSafe {Env : Type}
    (wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop) (wN : (Env × ℕ) × ℕ → Memory.Prog Unit)
    (w : ℕ) (a : ValPermArrays) (env : Env) (pending saved : ℕ) (t : Memory.State) : Prop where
  write_safe : wS w ((env, pending), saved) t
  done_le_frontier :
    a.doneBase + packedWords a.len 1 w ≤
      ((Memory.spec 0).clientState t (wN ((env, pending), saved))).frontier
  next_le_frontier :
    a.nextBase + packedWords a.len a.ptrBits w ≤
      ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState t (wN ((env, pending), saved)))
        (writePackedGenProg ((((a.doneBase, 0), (1, a.w)), pending), 1))).frontier

private structure CycleWritePost (w : ℕ) (a : ValPermArrays)
    (s₀ t t' : Memory.State) (sR : Set ℕ)
    (Inv : Memory.State → Prop) (oV nV : Fin a.len → Memory.State → ℕ)
    (pending cur : Fin a.len) : Prop where
  fr : t'.frontier = s₀.frontier
  wf : Memory.WellFormed w t'
  inv : Inv t'
  mod : Memory.Modifies (a.doneReg ∪ sR) s₀ t'
  done_eq : ∀ i : Fin a.len, readPacked a.doneBase 1 w t'.mem i.val =
    if i = pending then 1 else readPacked a.doneBase 1 w t.mem i.val
  nV_done : ∀ i : Fin a.len, readPacked a.doneBase 1 w t'.mem i.val = 1 → nV i t' = oV i s₀
  oV_undone : ∀ i : Fin a.len, i ≠ cur →
    readPacked a.doneBase 1 w t'.mem i.val = 0 → oV i t' = oV i s₀

private def CycleStepPost {Env : Type} (rO : Env × ℕ → Memory.Prog ℕ)
    (wN : (Env × ℕ) × ℕ → Memory.Prog Unit)
    (rS : ℕ → Env × ℕ → Memory.State → Prop) (wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop)
    (w cR cW : ℕ) (a : ValPermArrays) (env : Env)
    (nF pF : Fin a.len → Option (Fin a.len)) (s₀ t : Memory.State) (sR : Set ℕ)
    (Inv : Memory.State → Prop) (oV nV : Fin a.len → Memory.State → ℕ)
    (st : CycleState) : Prop :=
  CycleStepSafe rS wS rO wN w ((a, env), st) t ∧
  (Memory.spec w).ValidHistory t
    ((Memory.spec w).clientHistory t (cycleStepProg rO wN ((a, env), st))) ∧
  memoryCost (cycleStepProg rO wN ((a, env), st)) t ≤ 8 + cR + cW ∧
  Memory.Modifies (a.doneReg ∪ sR) t
    ((Memory.spec 0).clientState t (cycleStepProg rO wN ((a, env), st))) ∧
  CycleInv w a nF pF s₀ sR Inv oV nV
    ((Memory.spec 0).clientResult t (cycleStepProg rO wN ((a, env), st)))
    ((Memory.spec 0).clientState t (cycleStepProg rO wN ((a, env), st))) ∧
  cycleRank a w ((Memory.spec 0).clientResult t (cycleStepProg rO wN ((a, env), st)))
      ((Memory.spec 0).clientState t (cycleStepProg rO wN ((a, env), st))) <
    cycleRank a w st t

section CycleStepLemmas

variable {Env : Type} {w cR cW : ℕ} {a : ValPermArrays} {env : Env}
  {nF pF : Fin a.len → Option (Fin a.len)} {s₀ : Memory.State} {sR : Set ℕ}
  {Inv : Memory.State → Prop} {VOk : ℕ → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
  {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
  {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}

private theorem cycle_write_step {t : Memory.State}
    (ha : ValPermArraysValid w a nF pF s₀)
    (horig : ∀ i, VOk (oV i s₀)) (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (ht_fr : t.frontier = s₀.frontier) (hwt : Memory.WellFormed w t) (hinv : Inv t)
    (hmod : Memory.Modifies (a.doneReg ∪ sR) s₀ t)
    (hnV : ∀ i : Fin a.len, readPacked a.doneBase 1 w t.mem i.val = 1 → nV i t = oV i s₀)
    (pending cur : Fin a.len)
    (hoV : ∀ i : Fin a.len, i ≠ pending →
      readPacked a.doneBase 1 w t.mem i.val = 0 → oV i t = oV i s₀)
    (hnc : nF pending = some cur) (saved : ℕ) (hsaved : saved = oV pending s₀) :
    CycleWriteSafe wS wN w a env pending.val saved t ∧
    Memory.FramedTriple w t (cycleWriteProg wN a env pending.val saved) (cW + 4) (a.doneReg ∪ sR)
      fun _ t' => CycleWritePost w a s₀ t t' sR Inv oV nV pending cur := by
  have ha_t := ha.of_modifies hs.disj_arr ht_fr hmod
  obtain ⟨hwS, hw_spec⟩ := hs.write_spec t pending saved hinv hwt (hsaved ▸ horig pending)
  obtain ⟨_, t₂, _, ht₂, hw_eq, hmod₂, ⟨ht₂fr, hwt₂⟩, hinv₂, hnVp, hnVo, hoVo⟩ :=
    Memory.FramedTriple.exists_eq hw_spec
  obtain ⟨t₃, hmd⟩ := markDone_spec ha hs ht_fr hmod hmod₂ ht₂fr hwt₂ hinv₂ pending
  obtain ⟨hdone₃, hnV₃⟩ := done_write_post ha.w_pos hnV hmd.done_pres_t₂ pending
    (hnVp.trans hsaved) hnVo hmd.state_eq hmd.nV_eq
  refine ⟨⟨hwS, ht₂ ▸ ht₂fr ▸ ha.doneWords_eq ▸ ha_t.doneBase_add_le,
    by simpa only [ht₂, ha.w_eq, hmd.clientState_eq, hmd.frontier_eq, ht₂fr] using
      ha_t.nextBase_add_le⟩, ?_⟩
  have hw_eq' := (hw_eq.frame_mono (S' := a.doneReg ∪ sR) Set.subset_union_right).mono le_rfl
    fun _ _ h => (⟨rfl, h.2⟩ : _ = () ∧ _ = t₂)
  have hwd_ft := hmd.writeDone_ft.frame_mono (S' := a.doneReg ∪ sR) Set.subset_union_left
  simp only [cycleWriteProg, ha.w_eq]
  framed_walk
  exact ⟨hmd.frontier_eq.trans (ht₂fr.trans ht_fr), hmd.wf, hmd.inv, hmd.mod, hdone₃, hnV₃,
    fun i hic hi => by grind [hmd.oV_eq i, hdone₃ i, hoVo i, hoV i]⟩

private theorem cycleStep_finish {t : Memory.State} {st : CycleState}
    (hsafe : CycleStepSafe rS wS rO wN w ((a, env), st) t)
    (hft : Memory.FramedTriple w t (cycleStepProg rO wN ((a, env), st)) (8 + cR + cW)
      (a.doneReg ∪ sR) fun st' t' => CycleInv w a nF pF s₀ sR Inv oV nV st' t' ∧
        cycleRank a w st' t' < cycleRank a w st t) :
    CycleStepPost rO wN rS wS w cR cW a env nF pF s₀ t sR Inv oV nV st :=
  ⟨hsafe, framedTriple_iff_realization.mp hft⟩

private theorem cycleStep_mode0_enter_spec
    (ha : ValPermArraysValid w a nF pF s₀)
    (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (st : CycleState) (t : Memory.State) (hI : CycleInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len) (hm0 : st.mode = 0)
    (hdk : readPacked a.doneBase 1 w t.mem st.k = 0) :
    CycleStepPost rO wN rS wS w cR cW a env nF pF s₀ t sR Inv oV nV st := by
  have ha_t := ha.of_modifies hs.disj_arr hI.fr hI.mod
  have hd_t := framedTriple_readPacked0 (base := a.doneBase) (k := 1) ha.w_pos hguard
    (ha.doneWords_eq ▸ ha_t.doneBase_add_le)
  let kFin : Fin a.len := ⟨st.k, hguard⟩
  obtain ⟨hrS, hr_spec⟩ := hs.read_spec t kFin hI.inv hI.wf
  have hn_t := framedTriple_readPacked0 (base := a.nextBase) (k := a.ptrBits) ha.w_pos hguard
    ha_t.nextBase_add_le
  obtain ⟨curFin, hnc⟩ := Option.ne_none_iff_exists'.mp fun (h : nF kFin = none) => by
    grind [hI.sinks_done kFin h]
  have hnx_val : readPacked a.nextBase a.ptrBits w t.mem st.k = curFin.val + 1 := by
    simpa [hnc] using ha_t.next_enc kFin
  obtain ⟨_, _, _, ht₁r, _, _, _, ht₁r_eq⟩ := Memory.FramedTriple.exists_eq hr_spec
  refine cycleStep_finish (by
    constructor <;> grind [ha.w_eq, ha.w_pos, ha.ptrBits_le, ha.fits_len, ha_t.doneBase_add_le,
      ha.fits_len.of_le hguard, ha.doneWords_eq, ha_t.nextBase_add_le]) ?_
  have hr_ft := hr_spec
  simp only [cycleStepProg, pure_bind, hm0, ha.w_eq]
  framed_walk [hdk, hnx_val, Nat.succ_ne_zero curFin.val, Nat.add_sub_cancel]
  exact ⟨⟨hI.fr, hI.wf, hI.inv, hI.mod, le_rfl, hguard.le, hI.sinks_done, hI.nV_done,
    fun i _ => hI.oV_undone i (by omega), hI.lt_k_done, by grind,
    fun _ => ⟨hguard, kFin, kFin, curFin, rfl, rfl, rfl, rfl, hdk, hnc,
      hI.oV_undone kFin (by omega) hdk, by grind,
      fun i j hij => ⟨fun hi => Or.inr ((hI.mode0 hm0 i j hij).mp hi),
        fun hj => Or.inr ((hI.mode0 hm0 i j hij).mpr hj)⟩⟩⟩,
    by simp only [cycleRank, hm0, zero_ne_one, ↓reduceIte]; omega⟩

private theorem cycleStep_mode0_skip_spec
    (ha : ValPermArraysValid w a nF pF s₀)
    (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (st : CycleState) (t : Memory.State) (hI : CycleInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len) (hm0 : st.mode = 0)
    (hdk : readPacked a.doneBase 1 w t.mem st.k ≠ 0) :
    CycleStepPost rO wN rS wS w cR cW a env nF pF s₀ t sR Inv oV nV st := by
  have ha_t := ha.of_modifies hs.disj_arr hI.fr hI.mod
  have hd_t := framedTriple_readPacked0 (base := a.doneBase) (k := 1) ha.w_pos hguard
    (ha.doneWords_eq ▸ ha_t.doneBase_add_le)
  refine cycleStep_finish (by
    constructor <;> grind [ha.w_eq, ha.w_pos, ha.ptrBits_le, ha.fits_len, ha_t.doneBase_add_le,
      ha.fits_len.of_le hguard, ha.doneWords_eq]) ?_
  simp only [cycleStepProg, pure_bind, hm0, ha.w_eq]
  refine (hd_t.call (c₂ := 0) (Set.empty_subset _) fun dk td ⟨hdk', htd⟩ _ => ?_).mono
    (by omega) fun _ _ => id
  rw [htd, hdk', ite_eq_right hdk]
  exact .pure ⟨⟨hI.fr, hI.wf, hI.inv, hI.mod, Nat.zero_le 1, hguard, hI.sinks_done,
    hI.nV_done, fun i _ => hI.oV_undone i (by omega),
    fun i hi => (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (hI.lt_k_done i)
      (· ▸ by grind [readPacked_lt a.doneBase 1 w t.mem st.k]),
    fun _ => hI.mode0 hm0, by grind⟩,
    by simp only [cycleRank, hm0, zero_ne_one, ↓reduceIte]; omega⟩

private theorem cycleStep_mode0_spec
    (ha : ValPermArraysValid w a nF pF s₀)
    (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (st : CycleState) (t : Memory.State) (hI : CycleInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len) (hm0 : st.mode = 0) :
    CycleStepPost rO wN rS wS w cR cW a env nF pF s₀ t sR Inv oV nV st :=
  if hdk : readPacked a.doneBase 1 w t.mem st.k = 0 then
    cycleStep_mode0_enter_spec ha hs st t hI hguard hm0 hdk
  else
    cycleStep_mode0_skip_spec ha hs st t hI hguard hm0 hdk

private theorem cycle_done_arc_step {t t₃ : Memory.State}
    (hg : ValPermGraph a.len nF pF) {startFin pendingFin curFin : Fin a.len}
    (hnc : nF pendingFin = some curFin)
    (hsp : startFin ≠ pendingFin → readPacked a.doneBase 1 w t.mem startFin.val = 1 ∧
      ∃ p : Fin a.len, nF p = some pendingFin ∧ readPacked a.doneBase 1 w t.mem p.val = 1)
    (hcl : ∀ i j : Fin a.len, nF i = some j →
      (readPacked a.doneBase 1 w t.mem i.val = 1 →
        j = pendingFin ∨ readPacked a.doneBase 1 w t.mem j.val = 1) ∧
      (readPacked a.doneBase 1 w t.mem j.val = 1 →
        j = startFin ∨ readPacked a.doneBase 1 w t.mem i.val = 1))
    (hdone : ∀ i : Fin a.len, readPacked a.doneBase 1 w t₃.mem i.val =
      if i = pendingFin then 1 else readPacked a.doneBase 1 w t.mem i.val) :
    readPacked a.doneBase 1 w t₃.mem startFin.val = 1 ∧
    (∀ i : Fin a.len, readPacked a.doneBase 1 w t.mem i.val = 1 →
      readPacked a.doneBase 1 w t₃.mem i.val = 1) ∧
    ∀ i j : Fin a.len, nF i = some j →
      (readPacked a.doneBase 1 w t₃.mem i.val = 1 →
        j = curFin ∨ readPacked a.doneBase 1 w t₃.mem j.val = 1) ∧
      (readPacked a.doneBase 1 w t₃.mem j.val = 1 →
        j = startFin ∨ readPacked a.doneBase 1 w t₃.mem i.val = 1) := by
  refine ⟨by grind, fun i hi => by grind, fun i j hij => ⟨fun hi => by grind, fun hj => ?_⟩⟩
  by_cases h : j = pendingFin ∧ startFin ≠ pendingFin
  · obtain ⟨rfl, hne⟩ := h
    obtain ⟨_, p, hnp, hp1⟩ := hsp hne
    have := hg.next_inj hij hnp
    grind
  · grind

private theorem cycleStep_mode1_close_spec
    (ha : ValPermArraysValid w a nF pF s₀) (hg : ValPermGraph a.len nF pF)
    (horig : ∀ i, VOk (oV i s₀)) (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (st : CycleState) (t : Memory.State) (hI : CycleInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len) (hm0 : st.mode ≠ 0) (hcs_val : st.cur = st.start) :
    CycleStepPost rO wN rS wS w cR cW a env nF pF s₀ t sR Inv oV nV st := by
  have hm1 : st.mode = 1 := Nat.le_antisymm hI.mode_le (Nat.pos_of_ne_zero hm0)
  obtain ⟨_, startFin, pendingFin, curFin, hst_eq, hstk_eq, hpe_eq, hcu_eq, hpend0, hnc, hsaved,
    hsp, hcl⟩ := hI.mode1 hm1
  have ha_t := ha.of_modifies hs.disj_arr hI.fr hI.mod
  obtain ⟨hws, hwrite_ft⟩ := cycle_write_step ha horig hs hI.fr hI.wf hI.inv hI.mod hI.nV_done
    (pending := pendingFin) (cur := curFin)
    (fun i hne => hI.oV_undone i (fun _ => hpe_eq ▸ Fin.val_ne_of_ne hne)) hnc st.saved hsaved
  refine cycleStep_finish (by
    constructor <;> grind [ha.w_eq, ha.w_pos, ha.ptrBits_le, ha.fits_len, ha_t.doneBase_add_le,
      ha.fits_len.of_le hguard, hws.write_safe, hws.done_le_frontier, pendingFin.isLt]) ?_
  simp only [cycleStepProg, pure_bind, ite_eq_right hm0, ite_eq_left hcs_val, ← hpe_eq, ha.w_eq,
    ← bind_assoc]
  simp only [cycleWriteProg, ha.w_eq] at hwrite_ft
  refine (hwrite_ft.call (c₂ := 0) subset_rfl fun _ t₃ hpost _ => .pure ?_).mono
    (by omega) fun _ _ => id
  obtain ⟨hstart_done, hdone_mono, harc⟩ := cycle_done_arc_step hg hnc hsp hcl hpost.done_eq
  have := undone_sum_drop_step pendingFin hpend0 hpost.done_eq
  exact ⟨⟨hpost.fr, hpost.wf, hpost.inv, hpost.mod, Nat.zero_le 1, hguard,
    fun i hi => hdone_mono i (hI.sinks_done i hi), hpost.nV_done,
    fun i _ hi0 => hpost.oV_undone i (by grind) hi0,
    fun i hi => (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (hdone_mono i ∘ hI.lt_k_done i)
      (fun h => (Fin.ext (by omega) : i = startFin) ▸ hstart_done),
    fun _ i j hij => ⟨by grind, fun hj => ((harc i j hij).2 hj).elim
      (fun h => by grind [hg.next_inj hij (h ▸ (Fin.ext (by omega) : curFin = startFin) ▸ hnc),
        hpost.done_eq pendingFin]) id⟩, by grind⟩,
    by simp only [cycleRank, hm1, zero_ne_one, ↓reduceIte]; omega⟩

private theorem cycleStep_mode1_step_spec
    (ha : ValPermArraysValid w a nF pF s₀) (hg : ValPermGraph a.len nF pF)
    (horig : ∀ i, VOk (oV i s₀)) (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (st : CycleState) (t : Memory.State) (hI : CycleInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len) (hm0 : st.mode ≠ 0) (hcs_val : st.cur ≠ st.start) :
    CycleStepPost rO wN rS wS w cR cW a env nF pF s₀ t sR Inv oV nV st := by
  have hm1 : st.mode = 1 := Nat.le_antisymm hI.mode_le (Nat.pos_of_ne_zero hm0)
  obtain ⟨_, startFin, pendingFin, curFin, hst_eq, hstk_eq, hpe_eq, hcu_eq, hpend0, hnc, hsaved,
    hsp, hcl⟩ := hI.mode1 hm1
  have ha_t := ha.of_modifies hs.disj_arr hI.fr hI.mod
  have hcur0 : readPacked a.doneBase 1 w t.mem curFin.val = 0 := by
    grind [readPacked_lt a.doneBase 1 w t.mem curFin.val, (hcl pendingFin curFin hnc).2]
  have hcur_ne_pend : curFin ≠ pendingFin := fun hcp => by
    obtain ⟨_, p, hnp, hp1⟩ := hsp fun h => hcs_val (by grind)
    grind [hg.next_inj hnc (hcp ▸ hnp)]
  obtain ⟨hrS, hr_spec⟩ := hs.read_spec t curFin hI.inv hI.wf
  obtain ⟨_, t₁, _, ht₁, _, _, _, ht₁_eq⟩ := Memory.FramedTriple.exists_eq hr_spec
  obtain ⟨hws, hwrite_ft⟩ := cycle_write_step ha horig hs hI.fr hI.wf hI.inv hI.mod hI.nV_done
    (pending := pendingFin) (cur := curFin)
    (fun i hne => hI.oV_undone i (fun _ => hpe_eq ▸ Fin.val_ne_of_ne hne)) hnc st.saved hsaved
  obtain ⟨nxtFin, hnn⟩ := Option.ne_none_iff_exists'.mp fun (h : nF curFin = none) => by
    grind [hI.sinks_done curFin h]
  refine cycleStep_finish (by
    constructor <;> grind [ha.w_eq, ha.w_pos, ha.ptrBits_le, ha.fits_len, ha_t.doneBase_add_le,
      ha.fits_len.of_le hguard, hws.write_safe, hws.done_le_frontier, hws.next_le_frontier,
      pendingFin.isLt, curFin.isLt]) ?_
  simp only [cycleStepProg, pure_bind, ite_eq_right hm0, ite_eq_right hcs_val, ha.w_eq]
  rw [← hcu_eq, ← hpe_eq]
  refine (Memory.FramedTriple.call_eq hr_spec (Set.empty_subset _) (c₂ := cW + 6) ?_).mono
    (by omega) fun _ _ => id
  simp only [cycleWriteProg, ha.w_eq] at hwrite_ft
  rw [← bind_assoc]
  refine hwrite_ft.call (c₂ := 2) subset_rfl fun _ t' hpost _ => ?_
  have ha_t' := ha.of_modifies hs.disj_arr hpost.fr hpost.mod
  have hr_nx := framedTriple_readPacked0 ha.w_pos curFin.isLt ha_t'.nextBase_add_le
  have hnx_cur : readPacked a.nextBase a.ptrBits w t'.mem curFin.val = nxtFin.val + 1 := by
    simpa [hnn] using ha_t'.next_enc curFin
  framed_walk [hnx_cur, Nat.succ_ne_zero nxtFin.val, Nat.add_sub_cancel]
  have := undone_sum_drop_step pendingFin hpend0 hpost.done_eq
  obtain ⟨hstart_done', hdone_mono, harc⟩ := cycle_done_arc_step hg hnc hsp hcl hpost.done_eq
  exact ⟨⟨hpost.fr, hpost.wf, hpost.inv, hpost.mod, le_rfl, hguard.le,
    fun i hi => hdone_mono i (hI.sinks_done i hi), hpost.nV_done,
    fun i hne hi0 => hpost.oV_undone i (by grind) hi0,
    fun i hi => hdone_mono i (hI.lt_k_done i hi), by grind,
    fun _ => ⟨hguard, startFin, curFin, nxtFin, hst_eq, hstk_eq, rfl, rfl,
      by simp [hpost.done_eq curFin, hcur_ne_pend, hcur0], hnn,
      hI.oV_undone curFin (by grind) hcur0,
      fun _ => ⟨hstart_done', pendingFin, hnc, by simp [hpost.done_eq pendingFin]⟩, harc⟩⟩,
    by simp only [cycleRank, hm1, ↓reduceIte]; omega⟩

private theorem cycleStep_mode1_spec
    (ha : ValPermArraysValid w a nF pF s₀) (hg : ValPermGraph a.len nF pF)
    (horig : ∀ i, VOk (oV i s₀)) (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (st : CycleState) (t : Memory.State) (hI : CycleInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len) (hm0 : st.mode ≠ 0) :
    CycleStepPost rO wN rS wS w cR cW a env nF pF s₀ t sR Inv oV nV st :=
  if hcs_val : st.cur = st.start then
    cycleStep_mode1_close_spec ha hg horig hs st t hI hguard hm0 hcs_val
  else
    cycleStep_mode1_step_spec ha hg horig hs st t hI hguard hm0 hcs_val

private theorem twoPass_cycPhase_spec {s₂ : Memory.State}
    (ha : ValPermArraysValid w a nF pF s₀) (hg : ValPermGraph a.len nF pF)
    (horig : ∀ i, VOk (oV i s₀))
    (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (hopen : OpenPhasePost w a nF s₀ s₂ sR Inv oV nV) :
    whileSafe (fun d st => st.k < d.1.len) (cycleStepProg rO wN)
      (CycleStepSafe rS wS rO wN) w (a, env) (3 * a.len) ⟨0, 0, 0, 0, 0, 0⟩ s₂ ∧
    Memory.FramedTriple w s₂ (cyclePhaseProg rO wN (a, env)) ((8 + cR + cW) * (3 * a.len))
      (a.doneReg ∪ sR) fun _ t =>
        (t.frontier = s₀.frontier ∧ Memory.WellFormed w t) ∧ Inv t ∧
        ∀ i, nV i t = oV i s₀ := by
  have hcyc_rank0 : cycleRank a w ⟨0, 0, 0, 0, 0, 0⟩ s₂ ≤ 3 * a.len := by
    have : ∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w s₂.mem i.val) ≤ a.len :=
      (Finset.sum_le_sum fun _ _ => Nat.sub_le _ _).trans_eq (by simp)
    dsimp only [cycleRank]
    omega
  obtain ⟨hsafe_cyc, hv_cyc, hstop_cyc, hI_cyc, hmod_cyc, hcost_cyc⟩ :=
    boundedWhile_potential_spec (fun d st => st.k < d.1.len)
      (cycleStepProg rO wN) (CycleStepSafe rS wS rO wN) w (a, env) (8 + cR + cW)
      (CycleInv w a nF pF s₀ sR Inv oV nV) (cycleRank a w) (fun _ _ => 0) (a.doneReg ∪ sR)
      (fun st t _ hr0 => by dsimp only [cycleRank] at hr0 ⊢; split_ifs at hr0 <;> omega)
      (fun st t hI hguard => by
        obtain ⟨hs', hv', hc', hm', hI', hdrop⟩ :=
          if hm0 : st.mode = 0 then cycleStep_mode0_spec ha hs st t hI hguard hm0
          else cycleStep_mode1_spec ha hg horig hs st t hI hguard hm0
        exact ⟨hs', hv', by omega, hm', hI', hdrop⟩)
      (3 * a.len) ⟨0, 0, 0, 0, 0, 0⟩ s₂
      ⟨hopen.fr, hopen.wf, hopen.inv, hopen.mod, Nat.zero_le 1, Nat.zero_le _,
        hopen.sinks_done, hopen.nV_done, fun i _ => hopen.oV_undone i,
        fun _ h => absurd h (Nat.not_lt_zero _), fun _ => hopen.edge_done_iff, by grind⟩ hcyc_rank0
  dsimp only [cyclePhaseProg]
  exact ⟨hsafe_cyc, framedTriple_iff_realization.mpr ⟨hv_cyc,
    (by simpa only [Nat.add_zero, Nat.zero_add] using hcost_cyc : _ ≤ _).trans
      (Nat.mul_le_mul_left _ hcyc_rank0),
    hmod_cyc, ⟨hI_cyc.fr, hI_cyc.wf⟩, hI_cyc.inv, fun i => hI_cyc.nV_done i
      (hI_cyc.lt_k_done i (by grind [hI_cyc.k_le, i.isLt]))⟩⟩

end CycleStepLemmas

end CycleInternals

/-- Framed correctness-and-cost triple for `twoPassValPermProg` and precondition witness. -/
theorem twoPassValPermProg_framedTriple {w cR cW : ℕ} {s₀ : Memory.State}
    {Env : Type} {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    {a : ValPermArrays} {nF pF : Fin a.len → Option (Fin a.len)}
    (hwf : Memory.WellFormed w s₀) (ha : ValPermArraysValid w a nF pF s₀)
    (hg : ValPermGraph a.len nF pF) {env : Env} {sR : Set ℕ} {Inv : Memory.State → Prop}
    {VOk : ℕ → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
    (hinv : Inv s₀) (horig : ∀ i, VOk (oV i s₀))
    (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW) :
    TwoPassValPermPre rO wN rS wS w (a, env) s₀ ∧
    Memory.FramedTriple w s₀ (twoPassValPermProg rO wN (a, env))
      (a.doneWords + 5 * a.len * (cR + cW) + 44 * a.len) (a.doneReg ∪ sR) fun _ t =>
        (t.frontier = s₀.frontier ∧ Memory.WellFormed w t) ∧ Inv t ∧
        ∀ i, nV i t = oV i s₀ := by
  obtain ⟨_, s₁, _, hs₁, hfill_eq, hmod₁, hfr₁, hwf₁, hzero₁⟩ :=
    Memory.FramedTriple.exists_eq <|
      fillConstProg_spec hwf (Nat.two_pow_pos w) (by fits [ha.doneBase_add_le]) ha.doneBase_add_le
  obtain ⟨hsafe_open, hft_open, hopen_post⟩ :=
    openPhase_spec ha hg hinv horig hs hfr₁ hwf₁ hmod₁ hzero₁
  obtain ⟨hsafe_cyc, hft_cyc⟩ := twoPass_cycPhase_spec ha hg horig hs hopen_post
  refine ⟨⟨ha.w_eq, ha.w_pos, ha.ptrBits_le, ha.fits_len, ha.doneBase_add_le,
    hs₁ ▸ hsafe_open, hs₁ ▸ hsafe_cyc⟩, ?_⟩
  rw [twoPassValPermProg_eq]
  have hfill_ft := hfill_eq.weaken (S := a.doneReg ∪ sR)
    (fun _ hx => Or.inl (by simpa [ValPermArrays.doneReg] using hx))
    fun _ _ h _ => (⟨rfl, h.2⟩ : _ = () ∧ _ = s₁)
  refine Memory.FramedTriple.mono (c := a.doneWords +
      ((10 + cR + cW) * (2 * a.len) + (8 + cR + cW) * (3 * a.len))) ?_ (by nlinarith) fun _ _ => id
  obtain ⟨_, _, _, _, hcyc_eq, _, hcyc_post⟩ := Memory.FramedTriple.exists_eq hft_cyc
  have hft_open' := hft_open.mono le_rfl fun _ _ => id
  framed_walk [hs₁]
  exact hcyc_post

end Cslib.DataStructure.Dictionary.WordRAM

end
