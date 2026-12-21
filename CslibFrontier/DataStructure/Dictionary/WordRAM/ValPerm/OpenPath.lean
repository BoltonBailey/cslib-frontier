/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ValPerm.Basic
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Pass 1 of Two-Pass Value Permutation: Open-Path Resolution

Certifies `ValPerm.openPhaseProg`, the first loop of `twoPassValPermProg`. Starting from a cleared
`done` bitmap, Pass 1 scans slots `k = 0, …, len - 1` for undone sinks (`next[k] = none`),
relocates each sink's value, and walks backward along `prev` pointers until reaching the head of
each open path.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ValPerm.OpenPhasePost`: `Prop`-valued post-state
  structure established when Pass 1 finishes (all sinks are marked done and `done` is invariant
  along every `next` edge, leaving only disjoint cycles undone).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ValPerm.openPhase_spec`: loop safety, framed cost bound
  `(10 + cR + cW) * (2 * a.len)`, and `OpenPhasePost` for `ValPerm.openPhaseProg`.

## Implementation notes

* **Potential function:** `openRank st t = (a.len - st.k) + ∑ i, (1 - done[i]) ≤ 2 * a.len`.
  Every scan skip increments `st.k` by `1`, and every sink/backward-walk step marks an undone slot
  `done[u] := 1` (dropping the undone sum by `1` while not decreasing `st.k`).
* **Decoupling from Pass 2:** `OpenPhasePost` captures the exact interface between Pass 1 and
  Pass 2 without mentioning `CycleState` or `CycleInv`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ValPerm

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-- Post-state invariants established upon completion of Pass 1 (`openPhaseProg`). -/
structure OpenPhasePost (w : ℕ) (a : ValPermArrays)
    (nF : Fin a.len → Option (Fin a.len)) (s₀ s₂ : Memory.State) (sR : Set ℕ)
    (Inv : Memory.State → Prop) (oV nV : Fin a.len → Memory.State → ℕ) : Prop where
  /-- Frontier is unchanged from `s₀`. -/
  fr : s₂.frontier = s₀.frontier
  /-- Post-state is well-formed at word width `w`. -/
  wf : Memory.WellFormed w s₂
  /-- Caller slot invariant holds at `s₂`. -/
  inv : Inv s₂
  /-- Memory modifications stay inside `a.doneReg ∪ sR`. -/
  mod : Memory.Modifies (a.doneReg ∪ sR) s₀ s₂
  /-- Every sink (`nF i = none`) has been resolved and marked done. -/
  sinks_done : ∀ i : Fin a.len, nF i = none → readPacked a.doneBase 1 w s₂.mem i.val = 1
  /-- Every done slot holds its original value in `nV`. -/
  nV_done : ∀ i : Fin a.len, readPacked a.doneBase 1 w s₂.mem i.val = 1 → nV i s₂ = oV i s₀
  /-- Every undone slot still holds its original value in `oV`. -/
  oV_undone : ∀ i : Fin a.len, readPacked a.doneBase 1 w s₂.mem i.val = 0 → oV i s₂ = oV i s₀
  /-- `done` is constant along every edge `nF i = some j`, leaving only disjoint cycles undone. -/
  edge_done_iff : ∀ i j : Fin a.len, nF i = some j →
    (readPacked a.doneBase 1 w s₂.mem i.val = 1 ↔ readPacked a.doneBase 1 w s₂.mem j.val = 1)

section OpenPathInternals

private structure OpenInv (w : ℕ) (a : ValPermArrays)
    (nF pF : Fin a.len → Option (Fin a.len)) (s₀ : Memory.State) (sR : Set ℕ)
    (Inv : Memory.State → Prop) (oV nV : Fin a.len → Memory.State → ℕ)
    (st : OpenPathState) (t : Memory.State) : Prop where
  fr : t.frontier = s₀.frontier
  wf : Memory.WellFormed w t
  inv : Inv t
  mod : Memory.Modifies (a.doneReg ∪ sR) s₀ t
  mode_le : st.mode ≤ 1
  k_le : st.k ≤ a.len
  nV_done : ∀ i : Fin a.len, readPacked a.doneBase 1 w t.mem i.val = 1 → nV i t = oV i s₀
  oV_undone : ∀ i : Fin a.len, readPacked a.doneBase 1 w t.mem i.val = 0 → oV i t = oV i s₀
  fwd : ∀ i j : Fin a.len, nF i = some j →
    readPacked a.doneBase 1 w t.mem i.val = 1 → readPacked a.doneBase 1 w t.mem j.val = 1
  bwd : ∀ i j : Fin a.len, nF i = some j →
    readPacked a.doneBase 1 w t.mem j.val = 1 →
    readPacked a.doneBase 1 w t.mem i.val = 1 ∨ (st.mode = 1 ∧ i.val = st.cur)
  sinks : ∀ i : Fin a.len, nF i = none → i.val < st.k →
    readPacked a.doneBase 1 w t.mem i.val = 1
  mode1 : st.mode = 1 → st.k < a.len ∧ ∃ curFin : Fin a.len, curFin.val = st.cur ∧
    readPacked a.doneBase 1 w t.mem curFin.val = 0 ∧
    (∃ succ : Fin a.len, nF curFin = some succ ∧ readPacked a.doneBase 1 w t.mem succ.val = 1) ∧
    ∀ i : Fin a.len, nF i = none → i.val ≤ st.k → readPacked a.doneBase 1 w t.mem i.val = 1

private def openRank (a : ValPermArrays) (w : ℕ) (st : OpenPathState) (t : Memory.State) : ℕ :=
  (a.len - st.k) + ∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t.mem i.val)

private def openPathNextState (st : OpenPathState) (pv : ℕ) : OpenPathState :=
  if pv = 0 then ⟨0, st.k + 1, 0⟩ else ⟨1, st.k, pv - 1⟩

private structure OpenPathWritePost (w : ℕ) (a : ValPermArrays)
    (nF pF : Fin a.len → Option (Fin a.len)) (s₀ t t' : Memory.State) (sR : Set ℕ)
    (Inv : Memory.State → Prop) (oV nV : Fin a.len → Memory.State → ℕ)
    (u : Fin a.len) (pv : ℕ) : Prop where
  fr : t'.frontier = s₀.frontier
  wf : Memory.WellFormed w t'
  inv : Inv t'
  mod : Memory.Modifies (a.doneReg ∪ sR) s₀ t'
  pv_eq : pv = (pF u).elim 0 (·.val + 1)
  done_eq : ∀ i : Fin a.len, readPacked a.doneBase 1 w t'.mem i.val =
    if i = u then 1 else readPacked a.doneBase 1 w t.mem i.val
  nV_done : ∀ i : Fin a.len, readPacked a.doneBase 1 w t'.mem i.val = 1 → nV i t' = oV i s₀
  oV_undone : ∀ i : Fin a.len, readPacked a.doneBase 1 w t'.mem i.val = 0 → oV i t' = oV i s₀
  fwd : ∀ i j : Fin a.len, nF i = some j →
    readPacked a.doneBase 1 w t'.mem i.val = 1 → readPacked a.doneBase 1 w t'.mem j.val = 1

section StepLemmas

variable {Env : Type} {w cR cW : ℕ} {a : ValPermArrays} {env : Env}
  {nF pF : Fin a.len → Option (Fin a.len)} {s₀ : Memory.State} {sR : Set ℕ}
  {Inv : Memory.State → Prop} {VOk : ℕ → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
  {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
  {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}

private theorem openPath_advance_openInv {t t₃ : Memory.State}
    (hg : ValPermGraph a.len nF pF)
    (st : OpenPathState) (hguard : st.k < a.len) (u : Fin a.len)
    (hu0 : readPacked a.doneBase 1 w t.mem u.val = 0)
    (hsucc : ∀ j, nF u = some j → readPacked a.doneBase 1 w t.mem j.val = 1)
    (hbwd_u : ∀ i j : Fin a.len, nF i = some j →
      readPacked a.doneBase 1 w t.mem j.val = 1 →
      readPacked a.doneBase 1 w t.mem i.val = 1 ∨ i = u)
    (hfwd_t : ∀ i : Fin a.len, nF i = some u →
      readPacked a.doneBase 1 w t.mem i.val = 1 → readPacked a.doneBase 1 w t.mem u.val = 1)
    (hsinks_u : ∀ i : Fin a.len, nF i = none → i.val ≤ st.k → i ≠ u →
      readPacked a.doneBase 1 w t.mem i.val = 1)
    {pv : ℕ} (hpost : OpenPathWritePost w a nF pF s₀ t t₃ sR Inv oV nV u pv) :
    OpenInv w a nF pF s₀ sR Inv oV nV (openPathNextState st pv) t₃ ∧
    openRank a w (openPathNextState st pv) t₃ < openRank a w st t := by
  have hsinks_le (i : Fin a.len) (hi : nF i = none) (hle : i.val ≤ st.k) :
      readPacked a.doneBase 1 w t₃.mem i.val = 1 := by
    grind [hpost.done_eq i, hsinks_u i hi hle]
  refine ⟨⟨hpost.fr, hpost.wf, hpost.inv, hpost.mod,
      by grind [openPathNextState], by grind [openPathNextState],
      hpost.nV_done, hpost.oV_undone, hpost.fwd, ?_,
      fun i hi hlt => hsinks_le i hi (by grind [openPathNextState]), ?_⟩,
    by grind [openRank, openPathNextState, undone_sum_drop_step u hu0 hpost.done_eq]⟩
  · intro i j hij hj
    by_cases hju : j = u
    · exact Or.inr (by grind [(hg.next_iff_prev i u).mp (hju ▸ hij), openPathNextState,
        hpost.pv_eq])
    · exact Or.inl (by grind [hpost.done_eq j, hpost.done_eq i, hbwd_u i j hij])
  · rcases hp_eq : pF u with _ | prevFin
    · simp [openPathNextState, hpost.pv_eq, hp_eq]
    · have hn_prev : nF prevFin = some u := (hg.next_iff_prev prevFin u).mpr hp_eq
      simp only [show openPathNextState st pv = ⟨1, st.k, prevFin.val⟩ by
        simp [openPathNextState, hpost.pv_eq, hp_eq]]
      exact fun _ => ⟨hguard, prevFin, rfl,
        by grind [hpost.done_eq prevFin, hsucc u, readPacked_lt a.doneBase 1 w t.mem prevFin.val,
          hfwd_t prevFin hn_prev],
        ⟨u, hn_prev, by simp [hpost.done_eq u]⟩, hsinks_le⟩

private theorem openPath_write_step {t : Memory.State} {st : OpenPathState}
    (ha : ValPermArraysValid w a nF pF s₀) (hg : ValPermGraph a.len nF pF)
    (horig : ∀ i, VOk (oV i s₀)) (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (hI : OpenInv w a nF pF s₀ sR Inv oV nV st t) (hguard : st.k < a.len)
    (u : Fin a.len) (hu0 : readPacked a.doneBase 1 w t.mem u.val = 0)
    (hsucc : ∀ j, nF u = some j → readPacked a.doneBase 1 w t.mem j.val = 1)
    (hbwd_u : ∀ i j : Fin a.len, nF i = some j →
      readPacked a.doneBase 1 w t.mem j.val = 1 →
      readPacked a.doneBase 1 w t.mem i.val = 1 ∨ i = u)
    (hsinks_u : ∀ i : Fin a.len, nF i = none → i.val ≤ st.k → i ≠ u →
      readPacked a.doneBase 1 w t.mem i.val = 1) :
    OpenPathSlotSafe rS wS rO wN w a env u.val t ∧
    Memory.FramedTriple w t
      (do
        let v ← rO (env, u.val)
        wN ((env, u.val), v)
        writePackedGenProg ((((a.doneBase, 0), (1, w)), u.val), 1)
        let pv ← readPackedGenProg (((a.prevBase, 0), (a.ptrBits, w)), u.val)
        if pv = 0 then pure ⟨0, st.k + 1, 0⟩ else pure ⟨1, st.k, pv - 1⟩)
      (cR + cW + 6) (a.doneReg ∪ sR)
      fun st' t' => OpenInv w a nF pF s₀ sR Inv oV nV st' t' ∧
        openRank a w st' t' < openRank a w st t := by
  have ha_t := ha.of_modifies hs.disj_arr hI.fr hI.mod
  obtain ⟨hrS, hr_spec⟩ := hs.read_spec t u hI.inv hI.wf
  obtain ⟨_, _, hr₁, ht₁, _, _, rfl, ht₁_eq⟩ := Memory.FramedTriple.exists_eq hr_spec
  rw [ht₁_eq] at ht₁
  obtain ⟨hwS, hw_spec⟩ := hs.write_spec t u (oV u t) hI.inv hI.wf (hI.oV_undone u hu0 ▸ horig u)
  obtain ⟨⟨⟩, t₂, _, ht₂, hw_eq, hmod₂, ⟨ht₂fr, hwt₂⟩, hinv₂, hnVu, hnVo, hoVo⟩ :=
    Memory.FramedTriple.exists_eq hw_spec
  obtain ⟨t₃, hmd⟩ := markDone_spec ha hs hI.fr hI.mod hmod₂ ht₂fr hwt₂ hinv₂ u
  obtain ⟨hdone₃, hnV₃⟩ := done_write_post ha.w_pos hI.nV_done hmd.done_pres_t₂ u
    (hnVu.trans (hI.oV_undone u hu0)) hnVo hmd.state_eq hmd.nV_eq
  refine ⟨⟨hrS, by rwa [ht₁, hr₁],
      by simpa only [ht₁, hr₁, ht₂, ht₂fr, ha.doneWords_eq] using ha_t.doneBase_add_le,
      by simpa only [ht₁, hr₁, ht₂, ht₂fr] using ha_t.prevBase_add_le⟩, ?_⟩
  refine (hr_spec.call_eq (Set.empty_subset _)
    ((hw_eq.frame_mono Set.subset_union_right).call_eq subset_rfl
      ((hmd.writeDone_ft.frame_mono Set.subset_union_left).call_eq subset_rfl
        ((framedTriple_readPacked0 (base := a.prevBase) (k := a.ptrBits) (s := t₃) (N := a.len)
          (idx := u.val) ha.w_pos u.isLt (hmd.frontier_eq ▸ ht₂fr ▸ ha_t.prevBase_add_le)).call_eq
            (c₂ := 0) (Set.empty_subset _) ?_)))).mono (by omega) fun _ _ h => h
  rw [(ha.of_modifies hs.disj_arr (hmd.frontier_eq.trans (ht₂fr.trans hI.fr)) hmd.mod).prev_enc u,
    ← apply_ite Pure.pure]
  exact Memory.FramedTriple.pure (openPath_advance_openInv hg st hguard u hu0 hsucc hbwd_u
    (fun i => hI.fwd i u) hsinks_u ⟨hmd.frontier_eq.trans (ht₂fr.trans hI.fr), hmd.wf, hmd.inv,
      hmd.mod, rfl, hdone₃, hnV₃,
      fun i hi => by grind [hdone₃ i, hsucc i, hoVo i, hI.oV_undone i, hmd.oV_eq i],
      fun i j hij hi => by grind [hdone₃ i, hdone₃ j, hsucc j, hI.fwd i j hij]⟩)

private theorem openPathStep_spec
    (ha : ValPermArraysValid w a nF pF s₀) (hg : ValPermGraph a.len nF pF)
    (horig : ∀ i, VOk (oV i s₀)) (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (st : OpenPathState) (t : Memory.State) (hI : OpenInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len) :
    OpenPathStepSafe rS wS rO wN w ((a, env), st) t ∧
    Memory.FramedTriple w t (openPathStepProg rO wN ((a, env), st)) (10 + cR + cW)
      (a.doneReg ∪ sR) fun st' t' => OpenInv w a nF pF s₀ sR Inv oV nV st' t' ∧
        openRank a w st' t' < openRank a w st t := by
  have ha_t := ha.of_modifies hs.disj_arr hI.fr hI.mod
  let mkSafe := OpenPathStepSafeAt.mk (rS := rS) (wS := wS) (rO := rO) (wN := wN) (env := env)
    (st := st) (s := t) ha.w_eq ha.w_pos ha.ptrBits_le ha.fits_len ha_t.doneBase_add_le
    (ha.fits_len.of_le hguard) (ha.doneWords_eq ▸ ha_t.doneBase_add_le)
  by_cases hm0 : st.mode = 0
  · have hbwd0 i j hij hj := (hI.bwd i j hij hj).resolve_right (by simp [hm0])
    have hsink_step (hdk : readPacked a.doneBase 1 w t.mem st.k = 0)
        (hnk : readPacked a.nextBase a.ptrBits w t.mem st.k = 0) :=
      openPath_write_step ha hg horig hs hI hguard ⟨st.k, hguard⟩ hdk
        (fun _ _ => by grind [ha_t.next_enc ⟨st.k, hguard⟩])
        (fun i j hij hj => Or.inl (hbwd0 i j hij hj))
        (fun i hi hle hne => hI.sinks i hi (by grind))
    have hskip (hns : ¬(readPacked a.doneBase 1 w t.mem st.k = 0 ∧
        readPacked a.nextBase a.ptrBits w t.mem st.k = 0)) :
        OpenInv w a nF pF s₀ sR Inv oV nV ⟨0, st.k + 1, 0⟩ t ∧
          openRank a w ⟨0, st.k + 1, 0⟩ t < openRank a w st t :=
      ⟨⟨hI.fr, hI.wf, hI.inv, hI.mod, Nat.zero_le 1, hguard, hI.nV_done, hI.oV_undone, hI.fwd,
        fun i j hij hj => Or.inl (hbwd0 i j hij hj), fun i hi hlt => by
          grind [ha_t.next_enc i, readPacked_lt a.doneBase 1 w t.mem i.val, hI.sinks i hi],
        by simp⟩, by grind [openRank]⟩
    refine ⟨mkSafe (fun _ => hguard) (fun _ _ => ha_t.nextBase_add_le)
      (fun _ hdk hnk => (hsink_step hdk hnk).1) (absurd hm0) (absurd hm0), ?_⟩
    dsimp only [openPathStepProg]
    simp only [pure_bind, hm0, ↓reduceIte, ha.w_eq]
    refine ((framedTriple_readPacked0 (base := a.doneBase) (k := 1) ha.w_pos hguard
      (ha.doneWords_eq ▸ ha_t.doneBase_add_le)).call_eq (c₂ := 2 + (cR + cW + 6))
        (Set.empty_subset _) ?_).mono (by omega) fun _ _ h => h
    split_ifs with hdk
    · refine (framedTriple_readPacked0 (base := a.nextBase) (k := a.ptrBits) ha.w_pos hguard
        ha_t.nextBase_add_le).call_eq (Set.empty_subset _) ?_
      split_ifs with hnk
      · exact (hsink_step hdk hnk).2
      · exact Memory.FramedTriple.pure (hskip fun h => hnk h.2)
    · exact Memory.FramedTriple.pure (hskip fun h => hdk h.1)
  · obtain ⟨_, curFin, hcur_eq, hcur0, ⟨succ, hsucc_nF, hsucc_done⟩, hsinks_le⟩ :=
      hI.mode1 (by grind [hI.mode_le])
    obtain ⟨hslot_safe, hslot_ft⟩ := openPath_write_step ha hg horig hs hI hguard curFin hcur0
      (fun j hj => Option.some.inj (hsucc_nF.symm.trans hj) ▸ hsucc_done)
      (fun i j hij hj => (hI.bwd i j hij hj).imp_right fun ⟨_, hic⟩ => Fin.ext (by omega))
      (fun i hi hle _ => hsinks_le i hi hle)
    refine ⟨mkSafe (by simp [hm0]) (by simp [hm0]) (by simp [hm0])
      (fun _ => hcur_eq ▸ curFin.isLt) (fun _ => hcur_eq ▸ hslot_safe), ?_⟩
    dsimp only [openPathStepProg]
    simpa only [pure_bind, ite_eq_right hm0, ← hcur_eq, ha.w_eq] using
      hslot_ft.mono (by omega) fun _ _ h => h

end StepLemmas

end OpenPathInternals

/-- Pass 1 correctness, safety, and cost specification starting after `done` is zeroed. -/
theorem openPhase_spec {w cR cW : ℕ} {s₀ s₁ : Memory.State}
    {Env : Type} {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    {a : ValPermArrays} {nF pF : Fin a.len → Option (Fin a.len)} {env : Env} {sR : Set ℕ}
    {Inv : Memory.State → Prop} {VOk : ℕ → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
    (ha : ValPermArraysValid w a nF pF s₀) (hg : ValPermGraph a.len nF pF)
    (hinv : Inv s₀) (horig : ∀ i, VOk (oV i s₀))
    (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (hfr₁ : s₁.frontier = s₀.frontier) (hwf₁ : Memory.WellFormed w s₁)
    (hmod₁ : Memory.Modifies (Set.Ico a.doneBase (a.doneBase + a.doneWords)) s₀ s₁)
    (hzero₁ : ∀ k < a.doneWords, s₁.mem (a.doneBase + k) = 0) :
    whileSafe (fun d st => st.k < d.1.len) (openPathStepProg rO wN)
      (OpenPathStepSafe rS wS rO wN) w (a, env) (2 * a.len) ⟨0, 0, 0⟩ s₁ ∧
    Memory.FramedTriple w s₁ (openPhaseProg rO wN (a, env)) ((10 + cR + cW) * (2 * a.len))
      (a.doneReg ∪ sR)
      (fun r t => r = (Memory.spec 0).clientResult s₁ (openPhaseProg rO wN (a, env)) ∧
        t = (Memory.spec 0).clientState s₁ (openPhaseProg rO wN (a, env))) ∧
    OpenPhasePost w a nF s₀ ((Memory.spec 0).clientState s₁ (openPhaseProg rO wN (a, env))) sR Inv
      oV nV := by
  have hdone_zero (i : Fin a.len) : readPacked a.doneBase 1 w s₁.mem i.val = 0 :=
    readPacked_eq_zero_of_zero_range ha.w_pos i.isLt fun x hx1 hx2 =>
      Nat.add_sub_cancel' hx1 ▸ hzero₁ _ (by grind [ha.doneWords_eq])
  obtain ⟨hinv₁, hoV₁, _⟩ := hs.done_pres s₀ s₁ hinv hwf₁ hfr₁ hmod₁
  have hopen_rank0 : openRank a w ⟨0, 0, 0⟩ s₁ ≤ 2 * a.len := by
    simp [openRank, hdone_zero, two_mul]
  obtain ⟨hsafe_open, hv_open, hstop_open, hI_open, hmod_open, hcost_open⟩ :=
    boundedWhile_potential_spec (fun d st => st.k < d.1.len)
      (openPathStepProg rO wN) (OpenPathStepSafe rS wS rO wN) w (a, env) (10 + cR + cW)
      (OpenInv w a nF pF s₀ sR Inv oV nV) (openRank a w) (fun _ _ => 0) (a.doneReg ∪ sR)
      (fun st t _ hr0 => by grind [openRank])
      (fun st t hI hguard => by
        obtain ⟨hs', hft⟩ := openPathStep_spec ha hg horig hs st t hI hguard
        obtain ⟨hv', hc', hm', hI', hdrop⟩ := framedTriple_iff_realization.mp hft
        exact ⟨hs', hv', by omega, hm', hI', hdrop⟩)
      (2 * a.len) ⟨0, 0, 0⟩ s₁
      ⟨hfr₁, hwf₁, hinv₁, hmod₁.mono Set.subset_union_left,
        Nat.zero_le 1, Nat.zero_le _, fun i hi => by grind [hdone_zero i], fun i _ => hoV₁ i,
        fun i _ _ hi => by grind [hdone_zero i], fun _ j _ hj => by grind [hdone_zero j],
        fun _ _ h => absurd h (Nat.not_lt_zero _), by simp⟩ hopen_rank0
  refine ⟨hsafe_open, framedTriple_iff_realization.mpr ⟨hv_open,
      (hcost_open.trans_eq (by omega)).trans (Nat.mul_le_mul_left _ hopen_rank0),
      hmod_open, rfl, rfl⟩,
    ⟨hI_open.fr, hI_open.wf, hI_open.inv, hI_open.mod,
      fun i hi => hI_open.sinks i hi (by grind [hI_open.k_le, i.isLt]),
      hI_open.nV_done, hI_open.oV_undone,
      fun i j hij => ⟨hI_open.fwd i j hij,
        fun hj => (hI_open.bwd i j hij hj).resolve_right fun ⟨hm, _⟩ =>
          hstop_open (hI_open.mode1 hm).1⟩⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.ValPerm

end
