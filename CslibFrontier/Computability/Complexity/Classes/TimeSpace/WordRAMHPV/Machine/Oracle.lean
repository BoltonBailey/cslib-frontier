/-
Copyright (c) 2026 Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick L. Leppelmeier, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Machine.Frame
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Machine.Internal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Stack-scanning ancestor oracle (`oracleDispatch`) for `WordRAMHPV.Machine`

Implements the local `iterateUntil` stack scan `oracleDispatch` for `oracle` frames (`kind = 3`),
its step-unfolding specification lemmas `oracleDispatch_nil` and `oracleDispatch_cons_*`, and its
`ComputableInSpaceWithOutput` certificate `oracleBody_inSpace`.
-/

public section

namespace Cslib.WordRAM.HPV

open Cslib.WordRAM Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput
open Cslib.WordRAM.HPV.Internal

private structure OracleScanSt where
  tau : ℕ
  addr : ℕ
  twoPowW : ℕ
  remL : List HPVFrame
  curIdx : ℕ
  done : Bool
  ans : Option ℕ

private instance : Inhabited OracleScanSt :=
  ⟨⟨0, 0, 0, [], 0, false, none⟩⟩

private enc_structure encOracleScanSt : OracleScanSt where
  tau : encNat,
  addr : encNat,
  twoPowW : encNat,
  remL : (encList encHPVFrame),
  curIdx : encNat,
  done : encBool,
  ans : (encSilentOption encNat)

private structure OracleScanIn where
  tau : ℕ
  addr : ℕ
  twoPowW : ℕ
  remL : List HPVFrame
  idx0 : ℕ

private enc_structure encOracleScanIn : OracleScanIn where
  tau : encNat,
  addr : encNat,
  twoPowW : encNat,
  remL : (encList encHPVFrame),
  idx0 : encNat

private def oracleScanStep (st : OracleScanSt) : OracleScanSt :=
  if st.done then st
  else if st.remL.isEmpty then { st with done := true, ans := none }
  else
    let g := st.remL.headD default
    if g.kind = 3 then
      let jmp := min (g.i + 1) st.remL.tail.length
      { st with remL := st.remL.tail.drop (g.i + 1), curIdx := st.curIdx + jmp + 1 }
    else if !g.layerActive then { st with remL := st.remL.tail, curIdx := st.curIdx + 1 }
    else if g.kind = 2 then
      let lk := codeLookup g.R st.twoPowW g.i g.code st.tau
      if lk.isSome then { st with done := true, ans := lk }
      else if g.mw.hasWrite && decide (st.addr = g.mw.addr) then
        { st with done := true, ans := some g.mw.val }
      else { st with remL := st.remL.tail, curIdx := st.curIdx + 1 }
    else if g.kind = 1 then
      if g.mw.hasWrite && decide (st.addr = g.mw.addr) then
        { st with done := true, ans := some g.mw.val }
      else { st with done := true, ans := none }
    else { st with remL := st.remL.tail, curIdx := st.curIdx + 1 }

private lemma codeLookup_le_code (hi V : ℕ) :
    ∀ M code tau v, codeLookup hi V M code tau = some v → v ≤ code := by
  intro M
  induction M with
  | zero =>
    intro _ _ _ h
    cases h
  | succ M ih =>
    intro code tau v h
    simp only [codeLookup] at h
    split_ifs at h with hhit
    · simp only [Option.some.injEq] at h
      rw [← h]
      exact (Nat.mod_le _ _).trans (Nat.mod_le _ _)
    · exact (ih _ _ _ h).trans (Nat.div_le_self _ _)

private def oracleScanMeas (st : OracleScanSt) : ℕ :=
  if st.done then 0 else st.remL.length + 1

private lemma oracleScanStep_cons {st : OracleScanSt} {g : HPVFrame} {rest : List HPVFrame}
    (hd : st.done = false) (hrem : st.remL = g :: rest) :
    oracleScanStep st =
      if g.kind = 3 then
        { st with remL := rest.drop (g.i + 1), curIdx := st.curIdx + min (g.i + 1) rest.length + 1 }
      else if !g.layerActive then { st with remL := rest, curIdx := st.curIdx + 1 }
      else if g.kind = 2 then
        let lk := codeLookup g.R st.twoPowW g.i g.code st.tau
        if lk.isSome then { st with done := true, ans := lk }
        else if g.mw.hasWrite && decide (st.addr = g.mw.addr) then
          { st with done := true, ans := some g.mw.val }
        else { st with remL := rest, curIdx := st.curIdx + 1 }
      else if g.kind = 1 then
        if g.mw.hasWrite && decide (st.addr = g.mw.addr) then
          { st with done := true, ans := some g.mw.val }
        else { st with done := true, ans := none }
      else { st with remL := rest, curIdx := st.curIdx + 1 } := by
  unfold oracleScanStep
  rw [ite_eq_right (by simp [hd]), ite_eq_right (by simp [hrem]), hrem]
  rfl

private lemma oracleScanStep_exists_done (st : OracleScanSt) :
    ∃ n, (oracleScanStep^[n] st).done = true := by
  refine exists_done_of_wf (measure oracleScanMeas).wf (fun s hd => ?_) st
  change oracleScanMeas (oracleScanStep s) < oracleScanMeas s
  cases hrem : s.remL with
  | nil => simp [oracleScanStep, oracleScanMeas, hd, hrem]
  | cons g rest =>
    rw [oracleScanStep_cons hd hrem]
    dsimp only
    split_ifs <;> simp [oracleScanMeas, hd, hrem]

private structure OracleScanBounded (tau addr twoPowW idx0 : ℕ) (rem0 : List HPVFrame)
    (st : OracleScanSt) : Prop where
  htau : st.tau = tau
  haddr : st.addr = addr
  htp : st.twoPowW = twoPowW
  hidx : st.curIdx + st.remL.length ≤ idx0 + rem0.length
  hlen : (encList encHPVFrame st.remL).length ≤ (encList encHPVFrame rem0).length
  hans : st.ans.elim 0 (fun v => (encNat v).length) ≤ (encList encHPVFrame rem0).length

private lemma oracleScanStep_preserves {tau addr twoPowW idx0 : ℕ} {rem0 : List HPVFrame}
    (st : OracleScanSt) (h : OracleScanBounded tau addr twoPowW idx0 rem0 st) :
    OracleScanBounded tau addr twoPowW idx0 rem0 (oracleScanStep st) := by
  by_cases hd : st.done = true
  · simpa [oracleScanStep, hd] using h
  have hdf : st.done = false := Bool.eq_false_iff.mpr hd
  cases hrem : st.remL with
  | nil =>
    rw [show oracleScanStep st = { st with done := true, ans := none } by
      simp [oracleScanStep, hdf, hrem]]
    exact { h with hans := Nat.zero_le _ }
  | cons g rest =>
    have hidx := h.hidx
    have hlen := h.hlen
    rw [hrem, List.length_cons] at hidx
    have hmem_g : (encHPVFrame g).length ≤ (encList encHPVFrame rem0).length :=
      (hrem ▸ length_le_encList_of_mem encHPVFrame List.mem_cons_self).trans hlen
    have hrest_le : (encList encHPVFrame rest).length ≤ (encList encHPVFrame rem0).length := by
      rw [hrem, ← List.singleton_append (x := g) (l := rest), encList_append,
        List.length_append] at hlen
      omega
    have htail : OracleScanBounded tau addr twoPowW idx0 rem0
        { st with remL := rest, curIdx := st.curIdx + 1 } :=
      { h with
        hidx := by
          dsimp only
          omega
        hlen := hrest_le }
    have hmw_val : (encNat g.mw.val).length ≤ (encList encHPVFrame rem0).length :=
      ((encWriteInfo_val_length_le g.mw).trans (encHPVFrame_mw_length_le g)).trans hmem_g
    rw [oracleScanStep_cons hdf hrem]
    dsimp only
    split_ifs with h3 hact h2 hlk hmw2 h1 hmw1
    · exact { h with
        hidx := by
          dsimp only
          rw [List.length_drop]
          omega
        hlen := (length_encList_sublist encHPVFrame (List.drop_sublist _ rest)).trans hrest_le }
    · exact htail
    · cases hcode : codeLookup g.R st.twoPowW g.i g.code st.tau with
      | none => simp [hcode] at hlk
      | some v =>
        have hv := length_encNat_mono (codeLookup_le_code _ _ _ _ _ _ hcode)
        exact { h with
          hans := by
            simpa only [hcode, Option.elim_some] using
              (hv.trans (encHPVFrame_code_length_le g)).trans hmem_g }
    · exact { h with hans := hmw_val }
    · exact htail
    · exact { h with hans := hmw_val }
    · exact { h with hans := Nat.zero_le _ }
    · exact htail

private noncomputable def oracleScanRun (tau addr twoPowW : ℕ) (rem0 : List HPVFrame) (idx0 : ℕ) :
    OracleScanSt :=
  runUntil oracleScanStep OracleScanSt.done oracleScanStep_exists_done
    ⟨tau, addr, twoPowW, rem0, idx0, false, none⟩

private lemma oracleScanStep_inSpace :
    ComputableInSpaceWithOutput oracleScanStep encOracleScanSt encOracleScanSt
      fun st => (encOracleScanSt st).length := by
  have _ : ComputableInSpaceWithOutput
      (fun st : OracleScanSt =>
        codeLookup (st.remL.headD default).R st.twoPowW (st.remL.headD default).i
          (st.remL.headD default).code st.tau)
      encOracleScanSt (encSilentOption encNat) fun st => (encOracleScanSt st).length := by
    refine budget_comp_linear codeLookup_inSpace (f := fun st : OracleScanSt =>
      (((st.remL.headD default).R, st.twoPowW),
        ((st.remL.headD default).i, (st.remL.headD default).code, st.tau))) ?_
    space
  space [oracleScanStep]

private lemma oracleScanRun_inSpace :
    ComputableInSpaceWithOutput
      (fun q : OracleScanIn => oracleScanRun q.tau q.addr q.twoPowW q.remL q.idx0)
      encOracleScanIn encOracleScanSt fun q => (encOracleScanIn q).length := by
  let init (q : OracleScanIn) : OracleScanSt :=
    ⟨q.tau, q.addr, q.twoPowW, q.remL, q.idx0, false, none⟩
  have hinit : ComputableInSpaceWithOutput init encOracleScanIn encOracleScanSt
      fun q => (encOracleScanIn q).length := by
    space [init]
  have hdone : ComputableInSpaceWithOutput OracleScanSt.done encOracleScanSt encBool
      fun st => (encOracleScanSt st).length := by
    space
  let B (q : OracleScanIn) := 32 * ((encOracleScanIn q).length + 1)
  have hstate (q : OracleScanIn) (j : ℕ) (_ : j ≤ Nat.find (oracleScanStep_exists_done (init q))) :
      (encOracleScanSt (oracleScanStep^[j] (init q))).length ≤ B q := by
    have hb : OracleScanBounded q.tau q.addr q.twoPowW q.idx0 q.remL
        (oracleScanStep^[j] (init q)) :=
      Set.MapsTo.iterate (s := {st | OracleScanBounded q.tau q.addr q.twoPowW q.idx0 q.remL st})
        oracleScanStep_preserves j ⟨rfl, rfl, rfl, le_rfl, le_rfl, Nat.zero_le _⟩
    have hrl := length_le_length_encList encHPVFrame q.remL
    have hidx_len : (encNat (oracleScanStep^[j] (init q)).curIdx).length ≤
        (encNat q.idx0).length + (encList encHPVFrame q.remL).length + 1 := by
      have hll := length_encNat_le_self q.remL.length
      exact (length_encNat_mono (Nat.le_trans (Nat.le_add_right _ _) hb.hidx)).trans
        ((length_encNat_add_le_add q.idx0 q.remL.length).trans (by omega))
    have hans_len : (encSilentOption encNat (oracleScanStep^[j] (init q)).ans).length ≤
        (encList encHPVFrame q.remL).length + 1 := by
      cases ha : (oracleScanStep^[j] (init q)).ans with
      | none => simp
      | some v =>
        have hv := hb.hans
        simp only [ha, Option.elim_some] at hv
        simp only [encSilentOption_some, List.length_cons]
        omega
    have hrem := hb.hlen
    enc_len [B, encOracleScanSt_apply, encOracleScanStFields,
      encOracleScanIn_apply, encOracleScanInFields, hb.htau, hb.haddr, hb.htp]
  have hit := runUntil_inSpace oracleScanStep_exists_done hinit oracleScanStep_inSpace hdone hstate
  exact hit.weaken (.of_le_linear 128 128 fun q => by
    dsimp only [B]
    omega)

private def oracleScanFinish (L targetA : ℕ) (s : ℕ × ℕ) (memVal : ℕ)
    (st : OracleScanSt) : HPVBodyOut :=
  if st.ans.isSome then (.inr ⟨true, true, st.ans.getD 0, TMCPU.defaultCPU⟩, s)
  else if st.remL.isEmpty then (.inr ⟨true, true, memVal, TMCPU.defaultCPU⟩, s)
  else
    let g := st.remL.headD default
    (.inl (oracleFrame L targetA st.curIdx,
      evalFrame g.L (g.L + g.j) targetA (g.i + 2) g.σL), s)

/-- Run the stack-scanning oracle loop from waiting stack suffix `l.drop k` at index `k`. -/
noncomputable def oracleDispatch (tau addr : ℕ) (s : ℕ × ℕ) (x : List Bool)
    (l : List HPVFrame) (k : ℕ) :
    ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ) :=
  oracleScanFinish tau addr s (initMem x addr) (oracleScanRun tau addr s.2 (l.drop k) k)

private def bodyStack : HPVBodyIn → List HPVFrame
  | (((_, l), _), _) => l

private def bodyInput : HPVBodyIn → List Bool
  | (_, (x, _)) => x

private lemma bodyStack_inSpace :
    ComputableInSpaceWithOutput bodyStack encHPVBodyIn (encList encHPVFrame) hpvBodyBudget := by
  have _ := budget_registers hpvBodyRegCov
  space [bodyStack]

private lemma oracleInitMem_inSpace :
    ComputableInSpaceWithOutput
      (fun q : HPVBodyIn => initMem (bodyInput q) (bodyFrame q).targetA)
      encHPVBodyIn encNat hpvBodyBudget := by
  have htA : ComputableInSpaceWithOutput (fun q : HPVBodyIn => (bodyFrame q).targetA)
      encHPVBodyIn encNat hpvBodyBudget :=
    encHPVFrame_targetA_budget bodyFrame_inSpace
  exact (budget_let (S := fun a => Nat.log2 (encProd encBits encNat a).length)
    htA initMem_ctx_inSpace hpvBodyRegCov (.of_le fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => by
      dsimp only
      rw [hpvBodyBudget_eq]
      omega)).of_enc_eq fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩ => rfl

private lemma oracleDispatch_inSpace (k : HPVBodyIn → ℕ)
    (hk : ComputableInSpaceWithOutput k encHPVBodyIn encNat hpvBodyBudget) :
    ComputableInSpaceWithOutput
      (fun q : HPVBodyIn =>
        oracleDispatch (bodyFrame q).L (bodyFrame q).targetA (bodyScale q) (bodyInput q)
          (bodyStack q) (k q))
      encHPVBodyIn encHPVBodyOut hpvBodyBudget := by
  have hscan : ComputableInSpaceWithOutput
      (fun q : HPVBodyIn =>
        oracleScanRun (bodyFrame q).L (bodyFrame q).targetA (bodyScale q).2
          ((bodyStack q).drop (k q)) (k q))
      encHPVBodyIn encOracleScanSt hpvBodyBudget := by
    refine (budget_comp_linear
      (f := fun q : HPVBodyIn =>
        OracleScanIn.mk (bodyFrame q).L (bodyFrame q).targetA (bodyScale q).2
          ((bodyStack q).drop (k q)) (k q))
      (g := fun p : OracleScanIn => oracleScanRun p.tau p.addr p.twoPowW p.remL p.idx0)
      oracleScanRun_inSpace ?_).of_enc_eq fun _ => rfl
    have _ := bodyFrame_inSpace
    have _ := bodyScale_inSpace
    have _ := bodyStack_inSpace
    have _ := hk
    space
  have hfin (st : HPVBodyIn → OracleScanSt)
      (hst : ComputableInSpaceWithOutput st encHPVBodyIn encOracleScanSt hpvBodyBudget) :
      ComputableInSpaceWithOutput
        (fun q : HPVBodyIn =>
          oracleScanFinish (bodyFrame q).L (bodyFrame q).targetA (bodyScale q)
            (initMem (bodyInput q) (bodyFrame q).targetA) (st q))
        encHPVBodyIn encHPVBodyOut hpvBodyBudget := by
    have _ := bodyFrame_inSpace
    have _ := bodyScale_inSpace
    have _ := oracleInitMem_inSpace
    have _ := hst
    simp only [oracleScanFinish, oracleFrame, evalFrame_eq]
    space [TMCPU.defaultCPU, WriteInfo.none]
  exact hfin _ hscan

/-- Dispatch step for `oracle` frames (`kind = 3`). -/
@[expose] noncomputable def oracleBody (c : HPVFrame × Option HPVRet) (l : List HPVFrame)
    (s : ℕ × ℕ) (x : List Bool) : ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ) :=
  let f := c.1
  if c.2.isSome then
    let r1 := c.2.getD HPVRet.fail
    if r1.wrote then (.inr ⟨true, true, r1.val, TMCPU.defaultCPU⟩, s)
    else oracleDispatch f.L f.targetA s x l (f.i + 1)
  else oracleDispatch f.L f.targetA s x l 0

/-- The oracle-frame branch (`kind = 3`) of `hpvBody` is computable within `hpvBodyBudget`. -/
theorem oracleBody_inSpace :
    ComputableInSpaceWithOutput
      (fun q : (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ) =>
        match q with | (((c, l), s), a) => oracleBody c l s a.1)
      (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) (encProd encBits encNat))
      (encProd (encSum (encProd encHPVFrame encHPVFrame) encHPVRet) (encProd encNat encNat))
      hpvBodyBudget := by
  have hi : ComputableInSpaceWithOutput (fun q : HPVBodyIn => (bodyFrame q).i + 1)
      encHPVBodyIn encNat hpvBodyBudget :=
    budget_comp_lin natSucc linear_succ (encHPVFrame_i_budget bodyFrame_inSpace)
  have _ := bodyOptRet_inSpace
  have _ := bodyRet_inSpace
  have _ := bodyScale_inSpace
  have _ := oracleDispatch_inSpace (fun q => (bodyFrame q).i + 1) hi
  have _ := oracleDispatch_inSpace (fun _ => 0) (budget_const 0)
  have hmain : ComputableInSpaceWithOutput
      (fun q : HPVBodyIn => oracleBody (bodyFrame q, bodyOptRet q) (bodyStack q) (bodyScale q)
        (bodyInput q))
      encHPVBodyIn encHPVBodyOut hpvBodyBudget := by
    have _ : ComputableInSpaceWithOutput (fun q : HPVBodyIn => (bodyOptRet q).getD HPVRet.fail)
        encHPVBodyIn encHPVRet hpvBodyBudget := bodyRet_inSpace
    space [oracleBody, TMCPU.defaultCPU]
  exact hmain.of_enc_eq fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, ⟨_, _⟩⟩ => rfl

/-! ### Stack-drop and `oracleDispatch` unfolding lemmas -/

/-- Step `l.drop (k + 1)` to `rest` given `l.drop k = g :: rest`. -/
theorem oracleStack_drop_succ {l : List HPVFrame} {k : ℕ} {g : HPVFrame} {rest : List HPVFrame}
    (hl : l.drop k = g :: rest) : l.drop (k + 1) = rest := by
  have := List.drop_add_one_eq_tail_drop (l := l) (i := k)
  rw [hl, List.tail_cons] at this
  exact this

/-- Advance `l.drop` across `min m rest.length + 1` steps given `l.drop k = g :: rest`. -/
theorem oracleStack_drop_jump {l : List HPVFrame} {k m : ℕ} {g : HPVFrame} {rest : List HPVFrame}
    (hl : l.drop k = g :: rest) :
    l.drop (k + min m rest.length + 1) = rest.drop m := by
  have hrest := oracleStack_drop_succ hl
  by_cases hlt : m ≤ rest.length
  · rw [min_eq_left hlt, show k + m + 1 = (k + 1) + m by omega, ← List.drop_drop, hrest]
  · have hge : rest.length ≤ m := by omega
    rw [min_eq_right hge, show k + rest.length + 1 = (k + 1) + rest.length by omega,
      ← List.drop_drop, hrest, List.drop_eq_nil_of_le le_rfl, List.drop_eq_nil_of_le hge]

private lemma oracleScanRun_term {tau addr twoPowW : ℕ} {remL : List HPVFrame} {curIdx : ℕ}
    {st1 : OracleScanSt}
    (h1 : oracleScanStep ⟨tau, addr, twoPowW, remL, curIdx, false, none⟩ = st1)
    (hd : st1.done = true) :
    oracleScanRun tau addr twoPowW remL curIdx = st1 := by
  unfold oracleScanRun
  rw [runUntil_term rfl (h1 ▸ hd), h1]

private lemma oracleScanRun_step {tau addr twoPowW : ℕ} {remL remL' : List HPVFrame}
    {curIdx curIdx' : ℕ}
    (h1 : oracleScanStep ⟨tau, addr, twoPowW, remL, curIdx, false, none⟩ =
      ⟨tau, addr, twoPowW, remL', curIdx', false, none⟩) :
    oracleScanRun tau addr twoPowW remL curIdx =
      oracleScanRun tau addr twoPowW remL' curIdx' := by
  unfold oracleScanRun
  rw [runUntil_of_not_done rfl, h1]

/-- Unfolding `oracleDispatch` when `l.drop k = []`. -/
theorem oracleDispatch_nil (tau addr : ℕ) (s : ℕ × ℕ) (x : List Bool) (l : List HPVFrame)
    (k : ℕ) (hl : l.drop k = []) :
    oracleDispatch tau addr s x l k =
      (.inr ⟨true, true, initMem x addr, TMCPU.defaultCPU⟩, s) := by
  unfold oracleDispatch
  rw [oracleScanRun_term (st1 := ⟨tau, addr, s.2, l.drop k, k, true, none⟩)
    (by simp [oracleScanStep, hl]) rfl]
  simp [oracleScanFinish, hl]

/-- Unfolding `oracleDispatch` when `l.drop k` heads with an `oracle` frame (`kind = 3`). -/
theorem oracleDispatch_cons_oracle (tau addr : ℕ) (s : ℕ × ℕ) (x : List Bool) (l : List HPVFrame)
    (k : ℕ) {g : HPVFrame} {rest : List HPVFrame} (hl : l.drop k = g :: rest) (h3 : g.kind = 3) :
    oracleDispatch tau addr s x l k =
      oracleDispatch tau addr s x l (k + min (g.i + 1) rest.length + 1) := by
  unfold oracleDispatch
  have hstep : oracleScanStep ⟨tau, addr, s.2, l.drop k, k, false, none⟩ =
      ⟨tau, addr, s.2, l.drop (k + min (g.i + 1) rest.length + 1),
        k + min (g.i + 1) rest.length + 1, false, none⟩ := by
    rw [oracleStack_drop_jump hl]
    simp [oracleScanStep, hl, h3]
  exact congrArg (oracleScanFinish tau addr s (initMem x addr)) (oracleScanRun_step hstep)

/-- Unfolding `oracleDispatch` when `l.drop k` heads with an inactive or non-layer frame. -/
theorem oracleDispatch_cons_skip (tau addr : ℕ) (s : ℕ × ℕ) (x : List Bool) (l : List HPVFrame)
    (k : ℕ) {g : HPVFrame} {rest : List HPVFrame} (hl : l.drop k = g :: rest) (h3 : g.kind ≠ 3)
    (hskip : !g.layerActive = true ∨ g.kind ≠ 2 ∧ g.kind ≠ 1) :
    oracleDispatch tau addr s x l k = oracleDispatch tau addr s x l (k + 1) := by
  unfold oracleDispatch
  have hstep : oracleScanStep ⟨tau, addr, s.2, l.drop k, k, false, none⟩ =
      ⟨tau, addr, s.2, l.drop (k + 1), k + 1, false, none⟩ := by
    rw [oracleStack_drop_succ hl]
    rcases hskip with ha | ⟨h2, h1⟩
    · have ha' : g.layerActive = false := by
        revert ha
        cases g.layerActive <;> simp
      simp [oracleScanStep, hl, h3, ha']
    · simp only [oracleScanStep, Bool.false_eq_true, ↓reduceIte, hl, List.isEmpty_cons,
        List.headD_cons, h3, h2, h1, List.tail_cons]
      split_ifs <;> rfl
  exact congrArg (oracleScanFinish tau addr s (initMem x addr)) (oracleScanRun_step hstep)

/-- Unfolding `oracleDispatch` on an active `tryC1` layer (`kind = 2`). -/
theorem oracleDispatch_cons_c1 (tau addr : ℕ) (s : ℕ × ℕ) (x : List Bool) (l : List HPVFrame)
    (k : ℕ) {g : HPVFrame} {rest : List HPVFrame} (hl : l.drop k = g :: rest)
    (ha : g.layerActive = true) (h2 : g.kind = 2) :
    oracleDispatch tau addr s x l k =
      let lk := codeLookup g.R s.2 g.i g.code tau
      if lk.isSome then (.inr ⟨true, true, lk.getD 0, TMCPU.defaultCPU⟩, s)
      else if g.mw.hasWrite && decide (addr = g.mw.addr) then
        (.inr ⟨true, true, g.mw.val, TMCPU.defaultCPU⟩, s)
      else oracleDispatch tau addr s x l (k + 1) := by
  unfold oracleDispatch
  by_cases hlk : (codeLookup g.R s.2 g.i g.code tau).isSome = true
  · rw [ite_eq_left hlk, oracleScanRun_term
      (st1 := ⟨tau, addr, s.2, l.drop k, k, true, codeLookup g.R s.2 g.i g.code tau⟩)
      (by simp [oracleScanStep, hl, ha, h2, hlk]) rfl]
    simp [oracleScanFinish, hlk]
  · simp only [hlk, Bool.false_eq_true, ↓reduceIte]
    by_cases hmw : (g.mw.hasWrite && decide (addr = g.mw.addr)) = true
    · rw [ite_eq_left hmw, oracleScanRun_term
        (st1 := ⟨tau, addr, s.2, l.drop k, k, true, some g.mw.val⟩)
        (by simp [oracleScanStep, hl, ha, h2, hlk, hmw]) rfl]
      simp [oracleScanFinish]
    · have hstep : oracleScanStep ⟨tau, addr, s.2, l.drop k, k, false, none⟩ =
          ⟨tau, addr, s.2, l.drop (k + 1), k + 1, false, none⟩ := by
        rw [oracleStack_drop_succ hl]
        simp [oracleScanStep, hl, ha, h2, hlk, hmw]
      rw [ite_eq_right hmw]
      exact congrArg (oracleScanFinish tau addr s (initMem x addr)) (oracleScanRun_step hstep)

/-- Unfolding `oracleDispatch` on an active `tryC2` layer (`kind = 1`). -/
theorem oracleDispatch_cons_c2 (tau addr : ℕ) (s : ℕ × ℕ) (x : List Bool) (l : List HPVFrame)
    (k : ℕ) {g : HPVFrame} {rest : List HPVFrame} (hl : l.drop k = g :: rest)
    (ha : g.layerActive = true) (h1 : g.kind = 1) :
    oracleDispatch tau addr s x l k =
      if g.mw.hasWrite && decide (addr = g.mw.addr) then
        (.inr ⟨true, true, g.mw.val, TMCPU.defaultCPU⟩, s)
      else (.inl (oracleFrame tau addr k, evalFrame g.L (g.L + g.j) addr (g.i + 2) g.σL), s) := by
  unfold oracleDispatch
  by_cases hmw : (g.mw.hasWrite && decide (addr = g.mw.addr)) = true
  · rw [ite_eq_left hmw, oracleScanRun_term
      (st1 := ⟨tau, addr, s.2, l.drop k, k, true, some g.mw.val⟩)
      (by simp [oracleScanStep, hl, ha, h1, hmw]) rfl]
    simp [oracleScanFinish]
  · rw [ite_eq_right hmw, oracleScanRun_term
      (st1 := ⟨tau, addr, s.2, l.drop k, k, true, none⟩)
      (by simp [oracleScanStep, hl, ha, h1, hmw]) rfl]
    simp [oracleScanFinish, oracleFrame, hl]

end Cslib.WordRAM.HPV
