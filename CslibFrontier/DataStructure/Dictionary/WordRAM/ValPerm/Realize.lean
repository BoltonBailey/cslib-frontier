/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ValPerm.Basic
import CslibFrontier.Computability.WordRAM.Realization.Wire
import CslibFrontier.Computability.WordRAM.Realization.WordEncoding.Map

/-!
# Exact-Basis Word-RAM Realization of `twoPassValPermProg`

Proves `realizes_twoPassValPermProg`: given any uniform exact-basis realizations of the higher-order
slot reader `rO` and slot writer `wN`, `twoPassValPermProg rO wN` admits a uniform parameter-free
`Realizes .exact` certificate under `TwoPassValPermPre rO wN rS wS`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.realizes_twoPassValPermProg`: uniform exact-basis
  realization of `twoPassValPermProg` parameterized by an arbitrary environment encoding `encEnv`.

## Implementation notes

* **Compositional register wiring:** A local `WordEncoding Env` instance equips the parametric
  environment `encEnv` with `Wire` combinators (`Wire.fst`, `Wire.snd`, `Wire.prod`, `Wire.wordAt`,
  `Wire.bindConst`, `Wire.branchEq`), lifting concrete `realize`-proved packed-array and
  state-update primitives directly into `openPathStepProg`, `cycleStepProg`, and
  `twoPassValPermProg`.
* **Uniformity across environments:** Because `encEnv` is parametric of width `kEnv`, both
  `openPathStepProg` and `cycleStepProg` are realized once and reused by `permutePackedProg` and
  any custom `(rO, wN)` client.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open ValPerm

section Primitives

private theorem openPathStep_cost_pos {Env : Type} (rO : Env × ℕ → Memory.Prog ℕ)
    (wN : (Env × ℕ) × ℕ → Memory.Prog Unit) (x : (ValPermArrays × Env) × OpenPathState)
    (s : Memory.State) : 1 ≤ memoryCost (openPathStepProg rO wN x) s := by
  rcases x with ⟨⟨a, env⟩, st⟩
  simp only [openPathStepProg, pure_bind]
  split_ifs <;> simp only [memoryCost_bind', readPackedGenProg, writePackedGenProg,
    memoryCost_readPackedProg, memoryCost_writePackedProg] <;> omega

private theorem cycleStep_cost_pos {Env : Type} (rO : Env × ℕ → Memory.Prog ℕ)
    (wN : (Env × ℕ) × ℕ → Memory.Prog Unit) (x : (ValPermArrays × Env) × CycleState)
    (s : Memory.State) : 1 ≤ memoryCost (cycleStepProg rO wN x) s := by
  rcases x with ⟨⟨a, env⟩, st⟩
  simp only [cycleStepProg, pure_bind]
  split_ifs <;> simp only [memoryCost_bind', readPackedGenProg, writePackedGenProg,
    memoryCost_readPackedProg, memoryCost_writePackedProg] <;> omega

private theorem vp_readDone_realizes :
    Realizes .exact
      (fun x : ValPermArrays × ℕ => readPackedGenProg (((x.1.doneBase, 0), (1, x.1.w)), x.2))
      WordEncoding.encode WordEncoding.encode
      (fun w x s => x.1.w = w ∧ 0 < w ∧ x.2 < x.1.len ∧
        x.1.doneBase + packedWords x.1.len 1 w ≤ s.frontier) (fun _ _ => 0) := by
  realize [realizes_readPackedGen] cases ⟨a, idx⟩
  all_goals
    obtain ⟨hw, hw_pos, hidx, hfr⟩ := h
    first | exact Nat.one_lt_two_pow_iff.mpr hw_pos.ne' |
      exact ⟨a.len, hw.symm, hw_pos, hw_pos, hidx, hmem.frontier_fits.of_le hfr⟩

private theorem vp_writeDone_realizes :
    Realizes .exact
      (fun x : ValPermArrays × ℕ => writePackedGenProg ((((x.1.doneBase, 0), (1, x.1.w)), x.2), 1))
      WordEncoding.encode WordEncoding.encode
      (fun w x s => x.1.w = w ∧ 0 < w ∧ x.2 < x.1.len ∧
        x.1.doneBase + packedWords x.1.len 1 w ≤ s.frontier) (fun _ _ => 0) := by
  realize [realizes_writePackedGen] cases ⟨a, idx⟩
  all_goals
    obtain ⟨hw, hw_pos, hidx, hfr⟩ := h
    first | exact Nat.one_lt_two_pow_iff.mpr hw_pos.ne' |
      exact ⟨a.len, hw.symm, hw_pos, hw_pos, hidx, hmem.frontier_fits.of_le hfr⟩

private theorem vp_readNext_realizes :
    Realizes .exact
      (fun x : ValPermArrays × ℕ =>
        readPackedGenProg (((x.1.nextBase, 0), (x.1.ptrBits, x.1.w)), x.2))
      WordEncoding.encode WordEncoding.encode
      (fun w x s => x.1.w = w ∧ 0 < w ∧ x.1.ptrBits ≤ w ∧ x.2 < x.1.len ∧
        x.1.nextBase + packedWords x.1.len x.1.ptrBits w ≤ s.frontier) (fun _ _ => 0) := by
  realize [realizes_readPackedGen] cases ⟨a, idx⟩
  obtain ⟨hw, hw_pos, hpb, hidx, hfr⟩ := h
  exact ⟨a.len, hw.symm, hw_pos, hpb, hidx, hmem.frontier_fits.of_le hfr⟩

private theorem vp_readPrev_realizes :
    Realizes .exact
      (fun x : ValPermArrays × ℕ =>
        readPackedGenProg (((x.1.prevBase, 0), (x.1.ptrBits, x.1.w)), x.2))
      WordEncoding.encode WordEncoding.encode
      (fun w x s => x.1.w = w ∧ 0 < w ∧ x.1.ptrBits ≤ w ∧ x.2 < x.1.len ∧
        x.1.prevBase + packedWords x.1.len x.1.ptrBits w ≤ s.frontier) (fun _ _ => 0) := by
  realize [realizes_readPackedGen] cases ⟨a, idx⟩
  obtain ⟨hw, hw_pos, hpb, hidx, hfr⟩ := h
  exact ⟨a.len, hw.symm, hw_pos, hpb, hidx, hmem.frontier_fits.of_le hfr⟩

private theorem open_pureStep_realizes :
    Realizes .exact (fun k : ℕ => (pure ⟨0, k + 1, 0⟩ : Memory.Prog OpenPathState))
      WordEncoding.encode WordEncoding.encode (fun w k _ => Fits w (k + 1)) (fun _ _ => 0) := by
  realize
  exact h

private theorem open_pureBranch_realizes :
    Realizes .exact (fun x : ℕ × ℕ => (pure ⟨1, x.1, x.2 - 1⟩ : Memory.Prog OpenPathState))
      WordEncoding.encode WordEncoding.encode (fun w x _ => 0 < w ∧ 1 ≤ x.2) (fun _ _ => 0) := by
  realize
  all_goals first | exact Nat.one_lt_two_pow_iff.mpr h.1.ne' | exact h.2

private theorem cyc_pureDone_realizes :
    Realizes .exact (fun k : ℕ => (pure ⟨0, k + 1, 0, 0, 0, 0⟩ : Memory.Prog CycleState))
      WordEncoding.encode WordEncoding.encode (fun w k _ => Fits w (k + 1)) (fun _ _ => 0) := by
  realize
  exact h

private theorem cyc_pureWalk_realizes :
    Realizes .exact
      (fun x : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
        (pure ⟨1, x.1.1.1, x.1.1.2, x.1.2, x.2.1 - 1, x.2.2⟩ : Memory.Prog CycleState))
      WordEncoding.encode WordEncoding.encode (fun w x _ => 0 < w ∧ 1 ≤ x.2.1) (fun _ _ => 0) := by
  realize
  all_goals first | exact Nat.one_lt_two_pow_iff.mpr h.1.ne' | exact h.2

private theorem fillDone_realizes :
    Realizes .exact (fun a : ValPermArrays => fillConstProg a.doneBase 0 a.doneWords)
      WordEncoding.encode WordEncoding.encode (fun _ a s => a.doneBase + a.doneWords ≤ s.frontier)
      (fun _ _ => 0) := by
  realize [realizes_fillConstProg]
  exact h

private theorem openInit_realizes :
    Realizes .exact (fun _ : ValPermArrays => (pure ⟨0, 0, 0⟩ : Memory.Prog OpenPathState))
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private theorem cycInit_realizes :
    Realizes .exact (fun _ : ValPermArrays => (pure ⟨0, 0, 0, 0, 0, 0⟩ : Memory.Prog CycleState))
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

end Primitives

section StepRealize

variable {Env : Type} [WordEncoding Env]
  {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
  {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}

private theorem open_writeSlot_realizes
    (hR : Realizes .exact rO WordEncoding.encode WordEncoding.encode rS (fun _ _ => 0))
    (hW : Realizes .exact wN WordEncoding.encode WordEncoding.encode wS (fun _ _ => 0))
    (idxOf : OpenPathState → ℕ)
    (wIdx : Wire (fun x : ((ValPermArrays × Env) × OpenPathState) × ℕ => idxOf x.1.2)) :
    Realizes .exact
      (fun x : ((ValPermArrays × Env) × OpenPathState) × ℕ =>
        (do
          let v ← rO (x.1.1.2, idxOf x.1.2)
          wN ((x.1.1.2, idxOf x.1.2), v)
          writePackedGenProg ((((x.1.1.1.doneBase, 0), (1, x.1.1.1.w)), idxOf x.1.2), 1)
          let pv ← readPackedGenProg
            (((x.1.1.1.prevBase, 0), (x.1.1.1.ptrBits, x.1.1.1.w)), idxOf x.1.2)
          if pv = x.2 then pure ⟨0, x.1.2.k + 1, 0⟩ else pure ⟨1, x.1.2.k, pv - 1⟩ :
            Memory.Prog OpenPathState))
      WordEncoding.encode WordEncoding.encode
      (fun w x s => x.1.1.1.w = w ∧ 0 < w ∧ x.1.1.1.ptrBits ≤ w ∧ Fits w (x.1.2.k + 1) ∧
        idxOf x.1.2 < x.1.1.1.len ∧ x.2 = 0 ∧
        OpenPathSlotSafe rS wS rO wN w x.1.1.1 x.1.1.2 (idxOf x.1.2) s) (fun _ _ => 0) := by
  let E1 := ((ValPermArrays × Env) × OpenPathState) × ℕ
  let wA : Wire (fun x : E1 => x.1.1.1) := Wire.fst.projFst.projFst
  let wE : Wire (fun x : E1 => x.1.1.2) := Wire.fst.projFst.projSnd
  let wS : Wire (fun x : E1 => x.1.2) := Wire.fst.projSnd
  let wK : Wire (fun x : E1 => x.1.2.k) :=
    ⟨(wS.wordAt 1).ix, fun x j => encOpenPathState_coord_1 x.1.2 ▸ (wS.wordAt 1).encode_eq x j⟩
  have hr_o := (wE.prod wIdx).realizes hR
  have hw_n := ((wE.liftFst.prod wIdx.liftFst).prod Wire.snd).realizes hW
  have hwd := ((wA.liftFst (β := ℕ)).prod (wIdx.liftFst (β := ℕ))).realizes vp_writeDone_realizes
  have hrp := ((wA.liftFst (β := ℕ)).prod (wIdx.liftFst (β := ℕ))).realizes vp_readPrev_realizes
  let wZ0 : Wire (fun x : E1 => x.2) := Wire.snd
  let wZ0₂ : Wire (fun x : (E1 × ℕ) × ℕ => x.1.1.2) := (wZ0.liftFst (β := ℕ)).liftFst
  have hbr := Wire.snd.branchEq wZ0₂
    ((wK.liftFst (β := ℕ)).liftFst.realizes open_pureStep_realizes)
    (((wK.liftFst (β := ℕ)).liftFst.prod Wire.snd).realizes open_pureBranch_realizes)
  refine ((hr_o.bind₀ (Realizes.seq₀ hw_n (Realizes.seq₀ hwd (hrp.bind₀ hbr)))).congr fun _ => by
    simp only [PFunctor.FreeM.bind_eq_bind]).consequence (fun w x s _ _ h => ?_) (fun _ _ => le_rfl)
  obtain ⟨hw, hw_pos, hpb, hk1, hidx_lt, hx0, hslot⟩ := h
  refine ⟨hslot.read_safe, hslot.write_safe, ⟨hw, hw_pos, hidx_lt, hslot.done_le_frontier⟩,
    ⟨hw, hw_pos, hpb, hidx_lt, hslot.prev_le_frontier⟩, ?_⟩
  dsimp only
  split_ifs <;> [exact hk1; exact ⟨hw_pos, by omega⟩]

private theorem realizes_openPathStepProg
    (hR : Realizes .exact rO WordEncoding.encode WordEncoding.encode rS (fun _ _ => 0))
    (hW : Realizes .exact wN WordEncoding.encode WordEncoding.encode wS (fun _ _ => 0)) :
    Realizes .exact (openPathStepProg rO wN) WordEncoding.encode WordEncoding.encode
      (OpenPathStepSafe rS wS rO wN) (fun _ _ => 0) := by
  let E1 := ((ValPermArrays × Env) × OpenPathState) × ℕ
  let wA : Wire (fun x : E1 => x.1.1.1) := Wire.fst.projFst.projFst
  let wS : Wire (fun x : E1 => x.1.2) := Wire.fst.projSnd
  let wF (i : Fin 3) (f : OpenPathState → ℕ) (hf : ∀ st, encOpenPathState st i = f st) :
      Wire (fun x : E1 => f x.1.2) :=
    ⟨(wS.wordAt i).ix, fun x j => hf x.1.2 ▸ (wS.wordAt i).encode_eq x j⟩
  let wK := wF 1 OpenPathState.k encOpenPathState_coord_1
  have hskip := wK.realizes open_pureStep_realizes
  have hnx := ((wA.prod wK).realizes vp_readNext_realizes).bind₀ (Wire.snd.branchEq Wire.snd.liftFst
    (Wire.fst.realizes (open_writeSlot_realizes hR hW OpenPathState.k wK))
    (Wire.fst.realizes hskip))
  have hmode0 := ((wA.prod wK).realizes vp_readDone_realizes).bind₀
    (Wire.snd.branchEq Wire.snd.liftFst (Wire.fst.realizes hnx) (Wire.fst.realizes hskip))
  have hfull := Wire.bindConst 0 ((wF 0 OpenPathState.mode encOpenPathState_coord_0).branchEq
    Wire.snd hmode0 (open_writeSlot_realizes hR hW OpenPathState.cur
      (wF 2 OpenPathState.cur encOpenPathState_coord_2)))
  refine (hfull.congr fun ⟨⟨a, env⟩, st⟩ => by
    simp only [openPathStepProg, PFunctor.FreeM.bind_eq_bind]).consequence
    (fun w x s _ _ h => ?_) (fun _ _ => le_rfl)
  rcases x with ⟨⟨a, env⟩, st⟩
  refine ⟨Nat.two_pow_pos w, ?_⟩
  have hcs (b k n : ℕ) (t : Memory.State) :
      (Memory.spec 0).clientState t (readPackedProg b 0 k w n) = t := rfl
  by_cases hm0 : st.mode = 0
  · rw [ite_eq_left hm0]
    refine ⟨⟨h.w_eq, h.w_pos, h.mode0_k_lt hm0, h.done_le_frontier⟩, ?_⟩
    simp only [h.w_eq, readPackedGenProg, clientResult_readPackedProg, hcs, Nat.add_zero]
    split_ifs with hdk hnk
    · exact ⟨⟨trivial, h.w_pos, h.ptrBits_le, h.mode0_k_lt hm0, h.mode0_next_le_frontier hm0 hdk⟩,
        trivial, h.w_pos, h.ptrBits_le, h.k_succ_fits, h.mode0_k_lt hm0, trivial,
        h.mode0_slot hm0 hdk hnk⟩
    · exact ⟨⟨trivial, h.w_pos, h.ptrBits_le, h.mode0_k_lt hm0, h.mode0_next_le_frontier hm0 hdk⟩,
        h.k_succ_fits⟩
    · exact h.k_succ_fits
  · rw [ite_eq_right hm0]
    exact ⟨h.w_eq, h.w_pos, h.ptrBits_le, h.k_succ_fits, h.mode1_cur_lt hm0, rfl, h.mode1_slot hm0⟩

private theorem cyc_walkBranch_realizes {ε : Type} [WordEncoding ε]
    {z0 k st pend sv : ε → ℕ} (wz : Wire z0) (wk : Wire k)
    (ws : Wire st) (wp : Wire pend) (wsv : Wire sv) :
    Realizes .exact
      (fun x : ε × ℕ =>
        (if x.2 = z0 x.1 then pure ⟨0, k x.1 + 1, 0, 0, 0, 0⟩
         else pure ⟨1, k x.1, st x.1, pend x.1, x.2 - 1, sv x.1⟩ : Memory.Prog CycleState))
      WordEncoding.encode WordEncoding.encode
      (fun w x _ => if x.2 = z0 x.1 then Fits w (k x.1 + 1) else 0 < w ∧ 1 ≤ x.2)
      (fun _ _ => 0) :=
  Wire.snd.branchEq wz.liftFst (wk.liftFst.realizes cyc_pureDone_realizes)
    ((((wk.liftFst.prod ws.liftFst).prod wp.liftFst).prod
      (Wire.snd.prod wsv.liftFst)).realizes cyc_pureWalk_realizes)

private theorem realizes_cycleStepProg
    (hR : Realizes .exact rO WordEncoding.encode WordEncoding.encode rS (fun _ _ => 0))
    (hW : Realizes .exact wN WordEncoding.encode WordEncoding.encode wS (fun _ _ => 0)) :
    Realizes .exact (cycleStepProg rO wN) WordEncoding.encode WordEncoding.encode
      (CycleStepSafe rS wS rO wN) (fun _ _ => 0) := by
  let C1 := ((ValPermArrays × Env) × CycleState) × ℕ
  let wA : Wire (fun x : C1 => x.1.1.1) := Wire.fst.projFst.projFst
  let wE : Wire (fun x : C1 => x.1.1.2) := Wire.fst.projFst.projSnd
  let wS : Wire (fun x : C1 => x.1.2) := Wire.fst.projSnd
  let wZ0 : Wire (fun x : C1 => x.2) := Wire.snd
  let wF (i : Fin 6) (f : CycleState → ℕ) (hf : ∀ st, encCycleState st i = f st) :
      Wire (fun x : C1 => f x.1.2) :=
    ⟨(wS.wordAt i).ix, fun x j => hf x.1.2 ▸ (wS.wordAt i).encode_eq x j⟩
  let wK := wF 1 CycleState.k encCycleState_coord_1
  let wStart := wF 2 CycleState.start encCycleState_coord_2
  let wPend := wF 3 CycleState.pending encCycleState_coord_3
  let wCur := wF 4 CycleState.cur encCycleState_coord_4
  let wSaved := wF 5 CycleState.saved encCycleState_coord_5
  have hdone := wK.realizes cyc_pureDone_realizes
  have henter := ((wE.liftFst (β := ℕ) |>.prod (wK.liftFst (β := ℕ))).realizes hR).bind₀
    (((wA.liftFst.liftFst.prod wK.liftFst.liftFst).realizes vp_readNext_realizes).bind₀
      (cyc_walkBranch_realizes wZ0.liftFst.liftFst wK.liftFst.liftFst wK.liftFst.liftFst
        wK.liftFst.liftFst Wire.snd))
  have hmode0 := ((wA.prod wK).realizes vp_readDone_realizes).bind₀
    (Wire.snd.branchEq (wZ0.liftFst (β := ℕ)) henter (Wire.fst.realizes hdone))
  have hclose := Realizes.seq₀ (((wE.prod wPend).prod wSaved).realizes hW)
    (Realizes.seq₀ ((wA.prod wPend).realizes vp_writeDone_realizes) hdone)
  have hstep := ((wE.prod wCur).realizes hR).bind₀
    (Realizes.seq₀ (((wE.liftFst.prod wPend.liftFst).prod wSaved.liftFst).realizes hW)
      (Realizes.seq₀ ((wA.liftFst.prod wPend.liftFst).realizes vp_writeDone_realizes)
        (((wA.liftFst.prod wCur.liftFst).realizes vp_readNext_realizes).bind₀
          (cyc_walkBranch_realizes wZ0.liftFst wK.liftFst wStart.liftFst wCur.liftFst Wire.snd))))
  refine ((Wire.bindConst 0 ((wF 0 CycleState.mode encCycleState_coord_0).branchEq wZ0
    hmode0 (wCur.branchEq wStart hclose hstep))).congr fun ⟨⟨a, env⟩, st⟩ => by
    simp only [cycleStepProg, PFunctor.FreeM.bind_eq_bind]).consequence
    (fun w x s _ _ h => ?_) (fun _ _ => le_rfl)
  rcases x with ⟨⟨a, env⟩, st⟩
  refine ⟨Nat.two_pow_pos w, ?_⟩
  have hcs (b k n : ℕ) (t : Memory.State) :
      (Memory.spec 0).clientState t (readPackedProg b 0 k w n) = t := rfl
  by_cases hm0 : st.mode = 0
  · rw [ite_eq_left hm0]
    refine ⟨⟨h.w_eq, h.w_pos, h.mode0_k_lt hm0, h.mode0_done_le_frontier hm0⟩, ?_⟩
    simp only [h.w_eq, readPackedGenProg, clientResult_readPackedProg, hcs, Nat.add_zero]
    split_ifs with hdk hnx
    · exact ⟨h.mode0_read_safe hm0 hdk, ⟨trivial, h.w_pos, h.ptrBits_le, h.mode0_k_lt hm0,
        h.mode0_next_le_frontier hm0 hdk⟩, h.k_succ_fits⟩
    · exact ⟨h.mode0_read_safe hm0 hdk, ⟨trivial, h.w_pos, h.ptrBits_le, h.mode0_k_lt hm0,
        h.mode0_next_le_frontier hm0 hdk⟩, h.w_pos, by omega⟩
    · exact h.k_succ_fits
  · rw [ite_eq_right hm0]
    by_cases hcs_eq : st.cur = st.start
    · rw [ite_eq_left hcs_eq]
      exact ⟨h.mode1_close_write hm0 hcs_eq,
        ⟨h.w_eq, h.w_pos, h.mode1_pending_lt hm0, h.mode1_close_done hm0 hcs_eq⟩, h.k_succ_fits⟩
    · rw [ite_eq_right hcs_eq]
      refine ⟨h.mode1_step_read hm0 hcs_eq, h.mode1_step_write hm0 hcs_eq,
        ⟨h.w_eq, h.w_pos, h.mode1_pending_lt hm0, h.mode1_step_done hm0 hcs_eq⟩,
        ⟨h.w_eq, h.w_pos, h.ptrBits_le, h.mode1_step_cur_lt hm0 hcs_eq,
          h.mode1_step_next hm0 hcs_eq⟩, ?_⟩
      dsimp only
      split_ifs <;> [exact h.k_succ_fits; exact ⟨h.w_pos, by omega⟩]

private theorem vp_while_lt_len {St : Type} [WordEncoding St]
    (kIdx : Fin (WordEncoding.width St)) (kOf : St → ℕ)
    (hk : ∀ st, WordEncoding.encode st kIdx = kOf st)
    {step : (ValPermArrays × Env) × St → Memory.Prog St}
    {safe : ℕ → (ValPermArrays × Env) × St → Memory.State → Prop}
    (fuel : (ValPermArrays × Env) × St → ℕ)
    (hstep : Realizes .exact step WordEncoding.encode WordEncoding.encode safe (fun _ _ => 0))
    (hpos : ∀ x s, 1 ≤ memoryCost (step x) s) :
    Realizes .exact
      (fun x : (ValPermArrays × Env) × St =>
        boundedWhile (fun d st => kOf st < d.1.len) step x.1 (fuel x) x.2)
      WordEncoding.encode WordEncoding.encode
      (fun w x s => whileSafe (fun d st => kOf st < d.1.len) step safe w x.1 (fuel x) x.2 s)
      (fun _ _ => 0) := by
  let D := ValPermArrays × Env
  let c : Cond (WordEncoding.width (D × St)) :=
    .lt ((Wire.snd.wordAt kIdx).ix 0) ((Wire.fst.projFst.wordAt 4).ix 0)
  have hcond (d : D) (st : St) :
      test c ((appendWords WordEncoding.encode WordEncoding.encode) (d, st)) ↔
        kOf st < d.1.len := by
    change test c (WordEncoding.encode (d, st)) ↔ kOf st < d.1.len
    simp only [c, test, Cond.Holds, Wire.encode_word, hk]
    exact iff_of_eq (congrArg (kOf st < ·) (encValPermArrays_coord_4 d.1))
  refine ((Realizes.while₀ (WordEncoding.encode (α := D)) WordEncoding.encode c fuel hstep
    hpos).congr
    fun x => boundedWhile_congr _ _ (hcond x.1) (fun _ => rfl) (fuel x) x.2).consequence
    (fun _ x _ _ _ h => whileSafe_imp _ _ (fun st => (hcond x.1 st).symm)
      (fun _ => rfl) (fun _ _ _ hs => hs) h) (fun _ _ => le_rfl)

end StepRealize

/-- Uniform parameter-free `Realizes .exact` certificate for `twoPassValPermProg`. -/
theorem realizes_twoPassValPermProg {Env : Type} {kEnv : ℕ}
    (encEnv : Env ↪ (Fin kEnv → ℕ))
    {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    (hR : Realizes .exact rO (appendWords encEnv wordWords) wordWords rS (fun _ _ => 0))
    (hW : Realizes .exact wN (appendWords (appendWords encEnv wordWords) wordWords)
      WordEncoding.encode wS (fun _ _ => 0)) :
    Realizes .exact (twoPassValPermProg rO wN) (appendWords encValPermArrays encEnv)
      WordEncoding.encode (TwoPassValPermPre rO wN rS wS) (fun _ _ => 0) := by
  let _ : WordEncoding Env := ⟨kEnv, encEnv⟩
  have hopen_w := vp_while_lt_len (Env := Env) (St := OpenPathState) 1 OpenPathState.k
    encOpenPathState_coord_1 (fun x => 2 * x.1.1.len)
    (realizes_openPathStepProg hR hW) (openPathStep_cost_pos rO wN)
  have hcyc_w := vp_while_lt_len (Env := Env) (St := CycleState) 1 CycleState.k
    encCycleState_coord_1 (fun x => 3 * x.1.1.len)
    (realizes_cycleStepProg hR hW) (cycleStep_cost_pos rO wN)
  have hseq := (Realizes.seq₀ (Wire.fst.realizes fillDone_realizes)
    (Realizes.seq₀ ((Wire.fst.realizes openInit_realizes).bind₀ hopen_w)
      ((Wire.fst.realizes cycInit_realizes).bind₀ hcyc_w))).bind₀ Wire.pureUnit
  refine (hseq.congr (p' := twoPassValPermProg rO wN) fun d => by
    rw [twoPassValPermProg_eq]
    simp only [openPhaseProg, cyclePhaseProg, PFunctor.FreeM.bind_eq_bind, pure_bind,
      bind_assoc]).consequence (fun w d s _ _ h => ?_) (fun _ _ => le_rfl)
  have hcr_p (t : Memory.State) (a : CycleState) :
      (Memory.spec 0).clientResult t (pure a) = a := rfl
  have hcs_p (t : Memory.State) (a : CycleState) : (Memory.spec 0).clientState t (pure a) = t := rfl
  exact ⟨⟨h.done_le_frontier, ⟨trivial, h.openPath_safe⟩, trivial,
    by simpa only [openPhaseProg, PFunctor.FreeM.bind_eq_bind, pure_bind, hcr_p, hcs_p] using
      h.cycle_safe⟩, trivial⟩

end Cslib.DataStructure.Dictionary.WordRAM

end
