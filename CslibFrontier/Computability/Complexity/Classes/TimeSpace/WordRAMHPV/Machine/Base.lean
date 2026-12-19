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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Base Mode execution loop (`baseRun`, `baseBody`) for `WordRAMHPV.Machine`

Implements the local `iterateUntil` Base Mode execution loop `baseRun` and dispatch step
`baseBody` (`kind = 0`), together with word-size bounds for `stepAdvanceTMMin`, step-unfolding
lemmas `baseRun_step_*`, and the `ComputableInSpaceWithOutput` certificate `baseBody_inSpace`.
-/

public section

namespace Cslib.WordRAM.HPV

open Cslib.WordRAM Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput
open Cslib.WordRAM.HPV.Internal

/-! ### Register-value and `stepAdvanceTMMin` word-size bounds -/

private abbrev maxRegList (regs : List ℕ) : ℕ :=
  listMax id regs

private def maxConstInstr {B : Basis} {r : ℕ} : Instr B r → ℕ
  | .op (.const _ v) => v
  | _ => 0

private def maxConstProg {B : Basis} {r : ℕ} (p : Program B r) : ℕ :=
  listMax maxConstInstr p

private lemma maxRegList_getD {regs : List ℕ} (i : ℕ) : regs.getD i 0 ≤ maxRegList regs := by
  rw [List.getD_eq_getElem?_getD]
  cases hg : regs[i]? with
  | none => exact Nat.zero_le _
  | some v => exact le_listMax (f := id) (List.mem_of_getElem? hg)

private lemma maxRegList_set (regs : List ℕ) (i v : ℕ) :
    maxRegList (regs.set i v) ≤ max (maxRegList regs) v :=
  listMax_le fun a ha => by
    rcases List.mem_or_eq_of_mem_set ha with h | rfl
    · exact (le_listMax (f := id) h).trans (le_max_left _ _)
    · exact le_max_right _ _

private lemma length_encNat_maxRegList_le :
    ∀ (regs : List ℕ), (encNat (maxRegList regs)).length ≤ (encList encNat regs).length
  | [] => by simp [maxRegList, listMax]
  | a :: rest => by
    have ih := length_encNat_maxRegList_le rest
    change (encNat (max a (maxRegList rest))).length ≤ _
    rcases le_total a (maxRegList rest) with h | h
    · rw [max_eq_right h]
      enc_len
    · rw [max_eq_left h]
      enc_len

private lemma length_encList_nat_of_drop {r regM dropCap : ℕ} {regs : List ℕ}
    (hreg : ∀ v ∈ regs, v ≤ regM) (hdrop : (encList encNat (regs.drop r)).length ≤ dropCap) :
    (encList encNat regs).length ≤ r * (2 * (encNat regM).length + 1) + dropCap := by
  have htake : (encList encNat (regs.take r)).length ≤ r * (2 * (encNat regM).length + 1) :=
    (length_encList_le encNat (regs.take r) fun a ha =>
      length_encNat_mono (hreg a (List.take_subset r regs ha))).trans
      (Nat.mul_le_mul_right _ (List.length_take_le _ _))
  conv_lhs => rw [← List.take_append_drop r regs, encList_append, List.length_append]
  exact Nat.add_le_add htake hdrop

private lemma stepAdvanceTMMin_bound_op {B : Basis} {r : ℕ} (p : Program B r) (o : Op B r)
    {w twoPowW : ℕ} {s : TMCPU} (hp : p[s.pc]? = some (.op o)) :
    let w' := min w twoPowW.size
    let res := stepInstrTM (some (.op o)) ((w', twoPowW), s, 0)
    res.1.pc ≤ s.pc + 1 ∧
    maxRegList res.1.regs ≤ max (maxRegList s.regs) (2 ^ w' + maxConstProg p) ∧
    (res.1.regs.drop r = [] ∨ res.1.regs.drop r = s.regs.drop r) ∧
    res.2.addr ≤ maxRegList s.regs ∧
    res.2.val ≤ maxRegList s.regs := by
  have hc : maxConstInstr (.op o) ≤ maxConstProg p :=
    le_listMax (f := maxConstInstr) (List.mem_of_getElem? hp)
  cases o with
  | const d v =>
    dsimp only [stepInstrTM]
    have hv : v ≤ maxConstProg p := hc
    split_ifs
    · exact ⟨le_rfl,
        (maxRegList_set s.regs d.val v).trans (max_le (le_max_left _ _)
          (le_trans (hv.trans (Nat.le_add_left _ _)) (le_max_right _ _))),
        Or.inr (List.drop_set_of_lt d.isLt), Nat.zero_le _, Nat.zero_le _⟩
    · exact ⟨Nat.zero_le _, by simp [maxRegList, listMax], Or.inl List.drop_nil, Nat.zero_le _,
        Nat.zero_le _⟩
  | copy d src =>
    dsimp only [stepInstrTM]
    have hsrc := maxRegList_getD (regs := s.regs) src.val
    exact ⟨le_rfl, (maxRegList_set s.regs d.val _).trans (by omega),
      Or.inr (List.drop_set_of_lt d.isLt), Nat.zero_le _, Nat.zero_le _⟩
  | load d _ =>
    dsimp only [stepInstrTM]
    exact ⟨le_rfl, (maxRegList_set s.regs d.val 0).trans (by omega),
      Or.inr (List.drop_set_of_lt d.isLt), Nat.zero_le _, Nat.zero_le _⟩
  | store a src =>
    dsimp only [stepInstrTM]
    exact ⟨le_rfl, le_max_left _ _, Or.inr rfl, maxRegList_getD a.val, maxRegList_getD src.val⟩
  | alu f d args =>
    dsimp only [stepInstrTM]
    cases hi : interpChecked B (min w twoPowW.size) f (readArgs f args s.regs) with
    | none =>
      exact ⟨Nat.zero_le _, by simp [maxRegList, listMax], Or.inl List.drop_nil, Nat.zero_le _,
        Nat.zero_le _⟩
    | some val =>
      have hval : val < 2 ^ min w twoPowW.size := interpChecked_lt_two_pow hi
      exact ⟨le_rfl, (maxRegList_set s.regs d.val val).trans (by omega),
        Or.inr (List.drop_set_of_lt d.isLt), Nat.zero_le _, Nat.zero_le _⟩

private lemma stepAdvanceTMMin_bound {B : Basis} {r : ℕ} (p : Program B r) (w twoPowW : ℕ)
    (s : TMCPU) :
    let res := stepAdvanceTMMin p ((w, twoPowW), s, 0)
    res.1.pc ≤ max s.pc (programPCBound p + maxRegList s.regs + 1) ∧
    maxRegList res.1.regs ≤ max (maxRegList s.regs) (2 ^ min w twoPowW.size + maxConstProg p) ∧
    (res.1.regs.drop r = [] ∨ res.1.regs.drop r = s.regs.drop r) ∧
    res.2.addr ≤ maxRegList s.regs ∧
    res.2.val ≤ maxRegList s.regs := by
  dsimp only [stepAdvanceTMMin]
  rw [stepAdvanceTM_eq_stepInstr]
  by_cases hfh : (s.faulted || s.halted) = true
  · simp only [hfh, ↓reduceIte, WriteInfo.none]
    exact ⟨le_max_left _ _, le_max_left _ _, Or.inr True.intro, Nat.zero_le _, Nat.zero_le _⟩
  simp only [hfh, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases hp : p[s.pc]? with
  | none =>
    simp only [Option.map_none, Option.getD_none, stepInstrTM, WriteInfo.none]
    exact ⟨Nat.zero_le _, by simp [maxRegList, listMax], Or.inl List.drop_nil, Nat.zero_le _,
      Nat.zero_le _⟩
  | some ins =>
    simp only [Option.map_some, Option.getD_some]
    have hb := pcBound_of_getElem? hp
    cases ins with
    | rand _ _ =>
      simp only [stepInstrTM, WriteInfo.none]
      exact ⟨Nat.zero_le _, by simp [maxRegList, listMax], Or.inl List.drop_nil, Nat.zero_le _,
        Nat.zero_le _⟩
    | halt i =>
      simp only [stepInstrTM, WriteInfo.none]
      have hg := maxRegList_getD (regs := s.regs) i.val
      exact ⟨by omega, by simp [maxRegList, listMax], Or.inl List.drop_nil, Nat.zero_le _,
        Nat.zero_le _⟩
    | jump t =>
      dsimp only [instrJumpTarget] at hb
      simp only [stepInstrTM, WriteInfo.none]
      exact ⟨by omega, le_max_left _ _, Or.inr True.intro, Nat.zero_le _, Nat.zero_le _⟩
    | branch c t =>
      dsimp only [instrJumpTarget] at hb
      simp only [stepInstrTM, WriteInfo.none]
      refine ⟨?_, le_max_left _ _, Or.inr True.intro, Nat.zero_le _, Nat.zero_le _⟩
      split_ifs
      · exact hb.2.trans (by omega)
      · exact hb.1.trans (by omega)
    | op o =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := stepAdvanceTMMin_bound_op p o hp
      exact ⟨by omega, h2, h3, h4, h5⟩

private lemma stepQueryTM_bound {B : Basis} {r : ℕ} (p : Program B r) (s : TMCPU) :
    (stepQueryTM p s).getD 0 ≤ maxRegList s.regs := by
  rw [stepQueryTM_eq_instr]
  unfold stepQueryInstr
  by_cases hfh : (s.faulted || s.halted) = true
  · simp only [hfh, ↓reduceIte, Option.getD_none]
    exact Nat.zero_le _
  simp only [hfh, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases hpc : p[s.pc]? with
  | none =>
    simp only [Option.map_none, Option.getD_none]
    exact Nat.zero_le _
  | some ins =>
    simp only [Option.map_some, Option.getD_some]
    cases ins with
    | op o => cases o with
      | load _ a => exact maxRegList_getD a.val
      | const _ _ | copy _ _ | alu _ _ _ | store _ _ => exact Nat.zero_le _
    | jump _ | branch _ _ | halt _ | rand _ _ => exact Nat.zero_le _

/-! ### Local `iterateUntil` loop `baseAdvRun` -/

private structure BaseLocalSt where
  w : ℕ
  twoPowW : ℕ
  L : ℕ
  R : ℕ
  targetA : ℕ
  σL : TMCPU
  phase : ℕ
  d : ℕ
  stepIdx : ℕ
  curCPU : TMCPU
  curWrote : Bool
  curVal : ℕ
  chkAddr : ℕ
  status : ℕ
  qTau : ℕ
  qAddr : ℕ

private instance : Inhabited BaseLocalSt :=
  ⟨⟨0, 0, 0, 0, 0, default, 0, 0, 0, default, false, 0, 0, 0, 0, 0⟩⟩

private enc_structure encBaseLocalSt : BaseLocalSt where
  w : encNat,
  twoPowW : encNat,
  L : encNat,
  R : encNat,
  targetA : encNat,
  σL : encTMCPU,
  phase : encNat,
  d : encNat,
  stepIdx : encNat,
  curCPU : encTMCPU,
  curWrote : encBool,
  curVal : encNat,
  chkAddr : encNat,
  status : encNat,
  qTau : encNat,
  qAddr : encNat

private structure BaseRunIn where
  w : ℕ
  twoPowW : ℕ
  frame : HPVFrame

private enc_structure encBaseRunIn : BaseRunIn where
  w : encNat,
  twoPowW : encNat,
  frame : encHPVFrame

private def BaseLocalSt.ofFrame (w twoPowW : ℕ) (f : HPVFrame) : BaseLocalSt :=
  ⟨w, twoPowW, f.L, f.R, f.targetA, f.σL, f.subPhase, f.i, f.j,
    f.auxCPU, f.auxBool, f.auxVal, f.q, 0, 0, 0⟩

private def baseAdvNextD (st : BaseLocalSt) : BaseLocalSt :=
  if st.d + 1 < st.R - st.L then
    { st with
      phase := 0, d := st.d + 1, stepIdx := 0, curCPU := st.σL,
      curWrote := false, curVal := 0 }
  else
    { st with
      phase := 2, stepIdx := 0, curCPU := st.σL,
      curWrote := false, curVal := 0, chkAddr := st.targetA }

private def baseAdvStepBody {B : Basis} {r : ℕ} (p : Program B r) (st : BaseLocalSt)
    (lim : ℕ) : BaseLocalSt :=
  if st.stepIdx < lim then
    let sq := stepQueryTM p st.curCPU
    if sq.isSome then { st with status := 1, qTau := st.L + st.stepIdx, qAddr := sq.getD 0 }
    else
      let adv := stepAdvanceTMMin p ((st.w, st.twoPowW), st.curCPU, 0)
      if adv.1.faulted then { st with status := 3 }
      else
        let addrT := if st.phase = 2 then st.targetA else st.chkAddr
        let hit := adv.2.hasWrite && decide (adv.2.addr = addrT)
        { st with
          stepIdx := st.stepIdx + 1
          curCPU := adv.1
          curWrote := if hit then true else st.curWrote
          curVal := if hit then adv.2.val else st.curVal }
  else if st.phase = 0 then
    if st.curCPU.faulted then { st with status := 3 }
    else
      let sq := stepQueryTM p st.curCPU
      if sq.isSome then
        { st with
          phase := 1, stepIdx := 0, curCPU := st.σL, curWrote := false,
          curVal := 0, chkAddr := sq.getD 0 }
      else baseAdvNextD st
  else if st.phase = 1 then
    if st.curCPU.faulted || st.curWrote then { st with status := 3 }
    else baseAdvNextD st
  else
    if st.curCPU.faulted then { st with status := 3 } else { st with status := 2 }

private def baseAdvStep {B : Basis} {r : ℕ} (p : Program B r) (st : BaseLocalSt) :
    BaseLocalSt :=
  let lim := if st.phase = 2 then st.R - st.L else st.d
  if st.status ≠ 0 then st
  else if 2 < st.phase ∨ st.R ≤ st.L ∨ st.R - st.L < st.d ∨ lim < st.stepIdx then
    { st with status := 3 }
  else if st.phase ≠ 2 ∧ st.R - st.L ≤ st.d then { st with status := 3 }
  else baseAdvStepBody p st lim

private def baseAdvDone (st : BaseLocalSt) : Bool :=
  decide (st.status ≠ 0)

private abbrev BaseLex :=
  Prod.Lex (· < · : ℕ → ℕ → Prop)
    (Prod.Lex (· < · : ℕ → ℕ → Prop)
      (Prod.Lex (· < · : ℕ → ℕ → Prop) (· < · : ℕ → ℕ → Prop)))

private def baseAdvMeas (st : BaseLocalSt) : ℕ × ℕ × ℕ × ℕ :=
  (if st.status = 0 then 1 else 0,
    if st.phase = 2 then 0 else st.R - st.L - st.d,
    2 - st.phase,
    st.R - st.L - st.stepIdx)

private lemma baseAdvMeas_lt_of_status_ne {st st' : BaseLocalSt} (h0 : st.status = 0)
    (h1 : st'.status ≠ 0) : BaseLex (baseAdvMeas st') (baseAdvMeas st) :=
  Prod.Lex.left _ _ (by simp [h0, h1])

private lemma baseAdvMeas_lt_nextD {st : BaseLocalSt} (hp : st.phase ≠ 2)
    (hd : st.d < st.R - st.L) : BaseLex (baseAdvMeas (baseAdvNextD st)) (baseAdvMeas st) := by
  unfold baseAdvNextD
  by_cases hd1 : st.d + 1 < st.R - st.L
  · rw [ite_eq_left hd1]
    have h02 : (0 : ℕ) ≠ 2 := by decide
    dsimp only [baseAdvMeas]
    simp only [h02, hp, ↓reduceIte]
    exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))
  · rw [ite_eq_right hd1]
    dsimp only [baseAdvMeas]
    simp only [hp, ↓reduceIte]
    exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))

private lemma baseAdvStep_eq_or_fault {B : Basis} {r : ℕ} (p : Program B r) {st : BaseLocalSt}
    (h0 : st.status = 0) :
    baseAdvStep p st = { st with status := 3 } ∨
      (st.phase ≤ 2 ∧ st.L < st.R ∧ st.d ≤ st.R - st.L ∧
        st.stepIdx ≤ (if st.phase = 2 then st.R - st.L else st.d) ∧
        (st.phase ≠ 2 → st.d < st.R - st.L) ∧
        baseAdvStep p st =
          baseAdvStepBody p st (if st.phase = 2 then st.R - st.L else st.d)) := by
  unfold baseAdvStep
  dsimp only
  simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte]
  set lim := if st.phase = 2 then st.R - st.L else st.d
  by_cases hbad1 : 2 < st.phase ∨ st.R ≤ st.L ∨ st.R - st.L < st.d ∨ lim < st.stepIdx
  · exact Or.inl (ite_eq_left hbad1)
  by_cases hbad2 : st.phase ≠ 2 ∧ st.R - st.L ≤ st.d
  · rw [ite_eq_right hbad1]
    exact Or.inl (ite_eq_left hbad2)
  rw [ite_eq_right hbad1, ite_eq_right hbad2]
  exact Or.inr ⟨by omega, by omega, by omega, by omega, fun hne => by omega, rfl⟩

private lemma baseAdvStep_exists_done {B : Basis} {r : ℕ} (p : Program B r) (st : BaseLocalSt) :
    ∃ n, baseAdvDone ((baseAdvStep p)^[n] st) = true := by
  have hwf : WellFounded (InvImage BaseLex baseAdvMeas) :=
    InvImage.wf baseAdvMeas <| WellFounded.prod_lex Nat.lt_wfRel.wf <|
      WellFounded.prod_lex Nat.lt_wfRel.wf <|
        WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf
  refine exists_done_of_wf hwf (fun s hd => ?_) st
  have h0 : s.status = 0 := by simpa [baseAdvDone] using hd
  change BaseLex (baseAdvMeas (baseAdvStep p s)) (baseAdvMeas s)
  rcases baseAdvStep_eq_or_fault p h0 with hf | ⟨hp, hLR, hd_le, hsi_le, hd2, hstep⟩
  · rw [hf]
    exact baseAdvMeas_lt_of_status_ne h0 (Nat.succ_ne_zero 2)
  set lim := if s.phase = 2 then s.R - s.L else s.d
  have hlim : lim ≤ s.R - s.L := by
    dsimp only [lim]
    split_ifs <;> omega
  rw [hstep, baseAdvStepBody]
  by_cases hlt : s.stepIdx < lim
  · rw [ite_eq_left hlt]
    dsimp only
    by_cases hsq : (stepQueryTM p s.curCPU).isSome = true
    · rw [ite_eq_left hsq]
      exact baseAdvMeas_lt_of_status_ne h0 (Nat.succ_ne_zero 0)
    · rw [ite_eq_right hsq]
      by_cases hflt : (stepAdvanceTMMin p ((s.w, s.twoPowW), s.curCPU, 0)).1.faulted = true
      · rw [ite_eq_left hflt]
        exact baseAdvMeas_lt_of_status_ne h0 (Nat.succ_ne_zero 2)
      · rw [ite_eq_right hflt]
        dsimp only [baseAdvMeas]
        exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (by omega)))
  · rw [ite_eq_right hlt]
    dsimp only
    split_ifs with hph0 hfc0 hsq0 hph1 hbad hfc2
    · exact baseAdvMeas_lt_of_status_ne h0 (Nat.succ_ne_zero 2)
    · have h02 : (0 : ℕ) ≠ 2 := by decide
      have h12 : (1 : ℕ) ≠ 2 := by decide
      dsimp only [baseAdvMeas]
      simp only [hph0, h02, h12, ↓reduceIte]
      exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ (by omega)))
    · exact baseAdvMeas_lt_nextD (by omega) (hd2 (by omega))
    · exact baseAdvMeas_lt_of_status_ne h0 (Nat.succ_ne_zero 2)
    · exact baseAdvMeas_lt_nextD (by omega) (hd2 (by omega))
    · exact baseAdvMeas_lt_of_status_ne h0 (Nat.succ_ne_zero 2)
    · exact baseAdvMeas_lt_of_status_ne h0 (Nat.succ_ne_zero 1)

/-! ### Boundedness invariant and space certificate for `baseAdvRun` -/

private structure BaseStBounded (r wM tpM valM pcM regM dropCap : ℕ) (σL₀ : TMCPU)
    (st : BaseLocalSt) : Prop where
  hw : st.w = wM
  htp : st.twoPowW = tpM
  hL : st.L ≤ valM
  hR : st.R ≤ valM
  htA : st.targetA ≤ valM
  hσL : st.σL = σL₀
  hd : st.d ≤ valM
  hsi : st.stepIdx ≤ valM
  hph : st.phase ≤ valM
  hst : st.status ≤ 3
  hqT : st.qTau ≤ valM
  hqA : st.qAddr ≤ valM
  hcv : st.curVal ≤ valM
  hca : st.chkAddr ≤ valM
  hcpc : st.curCPU.pc ≤ pcM
  hcreg : maxRegList st.curCPU.regs ≤ regM
  hcdrop : (encList encNat (st.curCPU.regs.drop r)).length ≤ dropCap

private lemma baseAdvNextD_preserves {r wM tpM valM pcM regM dropCap : ℕ} {σL₀ : TMCPU}
    (hL : σL₀.pc ≤ pcM) (hLr : maxRegList σL₀.regs ≤ regM)
    (hLd : (encList encNat (σL₀.regs.drop r)).length ≤ dropCap) (h2v : 2 ≤ valM)
    {st : BaseLocalSt} (h : BaseStBounded r wM tpM valM pcM regM dropCap σL₀ st) :
    BaseStBounded r wM tpM valM pcM regM dropCap σL₀ (baseAdvNextD st) := by
  unfold baseAdvNextD
  split_ifs with hd1
  · exact { h with
      hd := by
        have := h.hR
        dsimp only
        omega
      hsi := Nat.zero_le _, hph := Nat.zero_le _, hcv := Nat.zero_le _,
      hcpc := h.hσL ▸ hL, hcreg := h.hσL ▸ hLr, hcdrop := h.hσL ▸ hLd }
  · exact { h with
      hsi := Nat.zero_le _, hph := h2v, hcv := Nat.zero_le _, hca := h.htA,
      hcpc := h.hσL ▸ hL, hcreg := h.hσL ▸ hLr, hcdrop := h.hσL ▸ hLd }

private lemma baseAdvStep_preserves_bounded {B : Basis} {r : ℕ} (p : Program B r)
    {wM tpM valM pcM regM dropCap : ℕ} {σL₀ : TMCPU}
    (hL : σL₀.pc ≤ pcM) (hLr : maxRegList σL₀.regs ≤ regM)
    (hLd : (encList encNat (σL₀.regs.drop r)).length ≤ dropCap)
    (hpc : programPCBound p + regM + 1 ≤ pcM)
    (hreg : 2 ^ min wM tpM.size + maxConstProg p ≤ regM)
    (hval : regM ≤ valM) (h2v : 2 ≤ valM)
    (st : BaseLocalSt) (h : BaseStBounded r wM tpM valM pcM regM dropCap σL₀ st) :
    BaseStBounded r wM tpM valM pcM regM dropCap σL₀ (baseAdvStep p st) := by
  by_cases h0 : st.status ≠ 0
  · simpa [baseAdvStep, h0] using h
  rcases baseAdvStep_eq_or_fault p (not_ne_iff.mp h0) with hf | ⟨_, _, hd_le, _, _, hstep⟩
  · rw [hf]
    exact { h with hst := le_rfl }
  have hq := (stepQueryTM_bound p st.curCPU).trans (h.hcreg.trans hval)
  obtain ⟨a1, a2, a3, _, a5⟩ := stepAdvanceTMMin_bound (r := r) p st.w st.twoPowW st.curCPU
  have hpc' : (stepAdvanceTMMin p ((st.w, st.twoPowW), st.curCPU, 0)).1.pc ≤ pcM :=
    a1.trans (max_le h.hcpc ((Nat.succ_le_succ (Nat.add_le_add_left h.hcreg _)).trans hpc))
  have hreg' :
      maxRegList (stepAdvanceTMMin p ((st.w, st.twoPowW), st.curCPU, 0)).1.regs ≤ regM :=
    a2.trans (max_le h.hcreg (h.hw ▸ h.htp ▸ hreg))
  have hdrop' : (encList encNat
      ((stepAdvanceTMMin p ((st.w, st.twoPowW), st.curCPU, 0)).1.regs.drop r)).length ≤
      dropCap :=
    a3.elim (fun he => by simp [he]) (fun he => by simpa [he] using h.hcdrop)
  set lim := if st.phase = 2 then st.R - st.L else st.d
  have hlim : lim ≤ st.R - st.L := by
    dsimp only [lim]
    split_ifs <;> omega
  rw [hstep, baseAdvStepBody]
  by_cases hlt : st.stepIdx < lim
  · rw [ite_eq_left hlt]
    dsimp only
    by_cases hsq : (stepQueryTM p st.curCPU).isSome = true
    · rw [ite_eq_left hsq]
      exact { h with
        hst := show 1 ≤ 3 by decide
        hqT := Nat.le_trans (show st.L + st.stepIdx ≤ st.R by omega) h.hR
        hqA := hq }
    · rw [ite_eq_right hsq]
      by_cases hflt : (stepAdvanceTMMin p ((st.w, st.twoPowW), st.curCPU, 0)).1.faulted = true
      · rw [ite_eq_left hflt]
        exact { h with hst := le_rfl }
      · rw [ite_eq_right hflt]
        refine { h with
          hsi := Nat.le_trans (show st.stepIdx + 1 ≤ st.R by omega) h.hR,
          hcpc := hpc', hcreg := hreg', hcdrop := hdrop', hcv := ?_ }
        dsimp only
        split_ifs <;> first | exact a5.trans (h.hcreg.trans hval) | exact h.hcv
  · rw [ite_eq_right hlt]
    dsimp only
    split_ifs with hph0 hfc0 hsq0 hph1 hbad hfc2
    · exact { h with hst := le_rfl }
    · exact { h with
        hsi := Nat.zero_le _, hph := Nat.le_trans (by decide : 1 ≤ 2) h2v, hcv := Nat.zero_le _,
        hca := hq, hcpc := h.hσL ▸ hL, hcreg := h.hσL ▸ hLr, hcdrop := h.hσL ▸ hLd }
    · exact baseAdvNextD_preserves hL hLr hLd h2v h
    · exact { h with hst := le_rfl }
    · exact baseAdvNextD_preserves hL hLr hLd h2v h
    · exact { h with hst := le_rfl }
    · exact { h with hst := show 2 ≤ 3 by decide }

private lemma length_encBaseLocalSt_le (st : BaseLocalSt) :
    (encBaseLocalSt st).length ≤
      2 * ((encNat st.w).length + (encNat st.twoPowW).length + (encNat st.L).length +
        (encNat st.R).length + (encNat st.targetA).length + (encTMCPU st.σL).length +
        (encNat st.phase).length + (encNat st.d).length + (encNat st.stepIdx).length +
        (encTMCPU st.curCPU).length + 1 + (encNat st.curVal).length +
        (encNat st.chkAddr).length + (encNat st.status).length + (encNat st.qTau).length +
        (encNat st.qAddr).length + 8) := by
  enc_len [encBaseLocalSt_apply, encBaseLocalStFields]

private lemma length_encBaseLocalSt_of_bounded {r wM tpM valM pcM regM dropCap : ℕ}
    {σL₀ : TMCPU} {st : BaseLocalSt} (h : BaseStBounded r wM tpM valM pcM regM dropCap σL₀ st) :
    (encBaseLocalSt st).length ≤
      64 * (r * (2 * (encNat regM).length + 1) + dropCap + (encTMCPU σL₀).length +
        (encNat pcM).length + (encNat valM).length + (encNat wM).length +
        (encNat tpM).length + 12) := by
  have hcur_len : (encTMCPU st.curCPU).length ≤
      8 * (r * (2 * (encNat regM).length + 1) + dropCap + (encNat pcM).length + 4) := by
    have _ := length_encNat_mono h.hcpc
    have _ := length_encList_nat_of_drop
      (fun v hv => (le_listMax (f := id) hv).trans h.hcreg) h.hcdrop
    enc_len [encTMCPU_apply, encTMCPUFields]
  have hs3 : (encNat st.status).length ≤ 2 := by
    rw [length_encNat_eq_size]
    exact (Nat.size_le_size h.hst).trans (by decide)
  have _ := length_encNat_mono h.hL
  have _ := length_encNat_mono h.hR
  have _ := length_encNat_mono h.htA
  have _ := length_encNat_mono h.hd
  have _ := length_encNat_mono h.hsi
  have _ := length_encNat_mono h.hph
  have _ := length_encNat_mono h.hqT
  have _ := length_encNat_mono h.hqA
  have _ := length_encNat_mono h.hcv
  have _ := length_encNat_mono h.hca
  have hbase := length_encBaseLocalSt_le st
  rw [h.hw, h.htp, h.hσL] at hbase
  omega

private lemma baseAdvStep_inSpace {B : Basis} (hB : LinearSpaceBasis B) {r : ℕ}
    (p : Program B r) :
    ComputableInSpaceWithOutput (baseAdvStep p) encBaseLocalSt encBaseLocalSt
      fun st => (encBaseLocalSt st).length := by
  have _ : ComputableInSpaceWithOutput (fun st : BaseLocalSt => stepQueryTM p st.curCPU)
      encBaseLocalSt (encSilentOption encNat) fun st => (encBaseLocalSt st).length :=
    budget_comp_linear (stepQueryTM_inSpace p) (encBaseLocalSt_curCPU_budget (budget_id (.refl _)))
  have _ : ComputableInSpaceWithOutput
      (fun st : BaseLocalSt => stepAdvanceTMMin p ((st.w, st.twoPowW), st.curCPU, 0))
      encBaseLocalSt (encProd encTMCPU encWriteInfo) fun st => (encBaseLocalSt st).length := by
    refine budget_comp_linear (stepAdvanceTMMin_inSpace hB p) ?_
    space
  space [baseAdvStep, baseAdvStepBody, baseAdvNextD]

private noncomputable def baseAdvRun {B : Basis} {r : ℕ} (p : Program B r) (q : BaseRunIn) :
    BaseLocalSt :=
  runUntil (baseAdvStep p) baseAdvDone (baseAdvStep_exists_done p)
    (BaseLocalSt.ofFrame q.w q.twoPowW q.frame)

private lemma length_encNat_add4_le (a b c d : ℕ) :
    (encNat (a + b + c + d)).length ≤
      (encNat a).length + (encNat b).length + (encNat c).length + (encNat d).length + 3 := by
  have _ := length_encNat_add_le_add (a + b + c) d
  have _ := length_encNat_add_le_add (a + b) c
  have _ := length_encNat_add_le_add a b
  omega

private lemma length_encBaseSt_val_bound {B : Basis} {r : ℕ} (p : Program B r)
    (w twoPowW : ℕ) (f : HPVFrame) :
    let regM := maxRegList f.σL.regs + maxRegList f.auxCPU.regs +
      2 ^ min w twoPowW.size + maxConstProg p
    let valM := f.L + f.R + f.targetA + f.subPhase + f.i + f.j + f.auxVal + f.q + regM + 2
    (encNat regM).length ≤
      (encTMCPU f.σL).length + (encTMCPU f.auxCPU).length + (encNat twoPowW).length +
        (encNat (maxConstProg p)).length + 4 ∧
    (encNat valM).length ≤
      9 * (encHPVFrame f).length + (encNat twoPowW).length +
        (encNat (maxConstProg p)).length + 17 := by
  dsimp only
  have hpow : (encNat (2 ^ min w twoPowW.size)).length ≤ (encNat twoPowW).length + 1 := by
    rw [length_encNat_two_pow, length_encNat_eq_size]
    have := min_le_right w twoPowW.size
    omega
  have _ := (length_encNat_maxRegList_le f.σL.regs).trans (encTMCPU_regs_length_le f.σL)
  have _ := (length_encNat_maxRegList_le f.auxCPU.regs).trans (encTMCPU_regs_length_le f.auxCPU)
  have _ := length_encNat_add4_le (maxRegList f.σL.regs) (maxRegList f.auxCPU.regs)
    (2 ^ min w twoPowW.size) (maxConstProg p)
  have hreg : (encNat (maxRegList f.σL.regs + maxRegList f.auxCPU.regs +
      2 ^ min w twoPowW.size + maxConstProg p)).length ≤
      (encTMCPU f.σL).length + (encTMCPU f.auxCPU).length + (encNat twoPowW).length +
        (encNat (maxConstProg p)).length + 4 := by omega
  have _ : 2 * (encTMCPU f.σL).length + 2 * (encTMCPU f.auxCPU).length ≤
      (encHPVFrame f).length := by
    enc_len [encHPVFrame_apply, encHPVFrameFields]
  have _ := encHPVFrame_L_length_le f
  have _ := encHPVFrame_R_length_le f
  have _ := encHPVFrame_targetA_length_le f
  have _ := encHPVFrame_subPhase_length_le f
  have _ := encHPVFrame_i_length_le f
  have _ := encHPVFrame_j_length_le f
  have _ := encHPVFrame_auxVal_length_le f
  have _ := encHPVFrame_q_length_le f
  have h2_len : (encNat 2).length = 2 := by
    rw [length_encNat_eq_size]
    decide
  have _ := length_encNat_add4_le (f.L + f.R + f.targetA + f.subPhase + f.i + f.j + f.auxVal)
    f.q (maxRegList f.σL.regs + maxRegList f.auxCPU.regs + 2 ^ min w twoPowW.size +
      maxConstProg p) 2
  have _ := length_encNat_add4_le (f.L + f.R + f.targetA + f.subPhase) f.i f.j f.auxVal
  have _ := length_encNat_add4_le f.L f.R f.targetA f.subPhase
  exact ⟨hreg, by omega⟩

private def baseRunCap {B : Basis} {r : ℕ} (p : Program B r) (q : BaseRunIn) : ℕ :=
  let f := q.frame
  let regM := maxRegList f.σL.regs + maxRegList f.auxCPU.regs +
    2 ^ min q.w q.twoPowW.size + maxConstProg p
  let valM := f.L + f.R + f.targetA + f.subPhase + f.i + f.j + f.auxVal + f.q + regM + 2
  let pcM := f.σL.pc + f.auxCPU.pc + programPCBound p + regM + 1
  let dropCap := (encList encNat f.σL.regs).length + (encList encNat f.auxCPU.regs).length
  64 * (r * (2 * (encNat regM).length + 1) + dropCap + (encTMCPU f.σL).length +
    (encNat pcM).length + (encNat valM).length + (encNat q.w).length +
    (encNat q.twoPowW).length + 12)

private lemma length_encBaseSt_linear_bound {B : Basis} {r : ℕ} (p : Program B r)
    (q : BaseRunIn) :
    baseRunCap p q ≤
      64 * (r + 16) * (encBaseRunIn q).length +
        64 * (r * (2 * (encNat (maxConstProg p)).length + 12) +
          (encNat (programPCBound p + 1)).length + 2 * (encNat (maxConstProg p)).length + 40) := by
  rcases q with ⟨w, twoPowW, f⟩
  dsimp only [baseRunCap]
  obtain ⟨hreg, hval⟩ := length_encBaseSt_val_bound p w twoPowW f
  have es12 : 2 * (encTMCPU f.σL).length + 2 * (encTMCPU f.auxCPU).length ≤
      (encHPVFrame f).length := by
    enc_len [encHPVFrame_apply, encHPVFrameFields]
  have hpc : (encNat (f.σL.pc + f.auxCPU.pc + programPCBound p +
      (maxRegList f.σL.regs + maxRegList f.auxCPU.regs + 2 ^ min w twoPowW.size +
        maxConstProg p) + 1)).length ≤
      (encNat f.σL.pc).length + (encNat f.auxCPU.pc).length +
        (encNat (programPCBound p + 1)).length + (encTMCPU f.σL).length +
        (encTMCPU f.auxCPU).length + (encNat twoPowW).length +
        (encNat (maxConstProg p)).length + 8 := by
    have hsum : f.σL.pc + f.auxCPU.pc + programPCBound p +
        (maxRegList f.σL.regs + maxRegList f.auxCPU.regs + 2 ^ min w twoPowW.size +
          maxConstProg p) + 1 =
        f.σL.pc + f.auxCPU.pc + (programPCBound p + 1) +
        (maxRegList f.σL.regs + maxRegList f.auxCPU.regs + 2 ^ min w twoPowW.size +
          maxConstProg p) := by omega
    rw [hsum]
    have _ := length_encNat_add4_le f.σL.pc f.auxCPU.pc (programPCBound p + 1)
      (maxRegList f.σL.regs + maxRegList f.auxCPU.regs + 2 ^ min w twoPowW.size +
        maxConstProg p)
    omega
  have _ := encHPVFrame_σL_length_le f
  have _ := encTMCPU_pc_length_le f.σL
  have _ := encTMCPU_pc_length_le f.auxCPU
  have _ := encTMCPU_regs_length_le f.σL
  have _ := encTMCPU_regs_length_le f.auxCPU
  have hqlen : (encBaseRunIn ⟨w, twoPowW, f⟩).length =
      2 * (encNat w).length + 1 + (2 * (encNat twoPowW).length + 1 + (encHPVFrame f).length) := by
    simp only [encBaseRunIn_apply, encBaseRunInFields, length_encProd]
  have hr_reg : r * (2 * (encNat (maxRegList f.σL.regs + maxRegList f.auxCPU.regs +
      2 ^ min w twoPowW.size + maxConstProg p)).length + 1) ≤
      r * ((encBaseRunIn ⟨w, twoPowW, f⟩).length + 2 * (encNat (maxConstProg p)).length + 12) := by
    refine Nat.mul_le_mul_left r ?_
    omega
  set base := (encBaseRunIn ⟨w, twoPowW, f⟩).length
  have _ : 64 * (r + 16) * base = 64 * (r * base) + 1024 * base := by ring
  have _ : r * (base + 2 * (encNat (maxConstProg p)).length + 12) =
      r * base + r * (2 * (encNat (maxConstProg p)).length + 12) := by ring
  omega

private lemma baseAdvRun_inSpace {B : Basis} (hB : LinearSpaceBasis B) {r : ℕ}
    (p : Program B r) :
    ComputableInSpaceWithOutput (baseAdvRun p) encBaseRunIn encBaseLocalSt
      fun q => (encBaseRunIn q).length := by
  let init (q : BaseRunIn) : BaseLocalSt := BaseLocalSt.ofFrame q.w q.twoPowW q.frame
  have hinit : ComputableInSpaceWithOutput init encBaseRunIn encBaseLocalSt
      fun q => (encBaseRunIn q).length := by
    space [init, BaseLocalSt.ofFrame]
  have hdone : ComputableInSpaceWithOutput baseAdvDone encBaseLocalSt encBool
      fun st => (encBaseLocalSt st).length := by
    space [baseAdvDone]
  have hstate (q : BaseRunIn) (j : ℕ)
      (_ : j ≤ Nat.find (baseAdvStep_exists_done p (init q))) :
      (encBaseLocalSt ((baseAdvStep p)^[j] (init q))).length ≤ baseRunCap p q := by
    rcases q with ⟨w, twoPowW, f⟩
    dsimp only [baseRunCap]
    set rM := maxRegList f.σL.regs + maxRegList f.auxCPU.regs +
      2 ^ min w twoPowW.size + maxConstProg p
    set vM := f.L + f.R + f.targetA + f.subPhase + f.i + f.j + f.auxVal + f.q + rM + 2
    set pM := f.σL.pc + f.auxCPU.pc + programPCBound p + rM + 1
    have hpow : 0 ≤ 2 ^ min w twoPowW.size := Nat.zero_le _
    have h0 : BaseStBounded r w twoPowW vM pM rM
        ((encList encNat f.σL.regs).length + (encList encNat f.auxCPU.regs).length) f.σL
        (init ⟨w, twoPowW, f⟩) := by
      dsimp only [init, BaseLocalSt.ofFrame]
      refine ⟨rfl, rfl, ?_, ?_, ?_, rfl, ?_, ?_, ?_, Nat.zero_le _, Nat.zero_le _,
        Nat.zero_le _, ?_, ?_, ?_, ?_,
        (length_encList_sublist encNat (List.drop_sublist r f.auxCPU.regs)).trans
          (Nat.le_add_left _ _)⟩
      all_goals
        dsimp only
        omega
    have hpres := baseAdvStep_preserves_bounded (r := r) (wM := w) (tpM := twoPowW)
      (valM := vM) (pcM := pM) (regM := rM)
      (dropCap := (encList encNat f.σL.regs).length + (encList encNat f.auxCPU.regs).length)
      (σL₀ := f.σL) p
      (by omega) (by omega)
      ((length_encList_sublist encNat (List.drop_sublist r f.σL.regs)).trans (Nat.le_add_right _ _))
      (by omega) (by omega) (by omega) (by omega)
    exact length_encBaseLocalSt_of_bounded
      (Set.MapsTo.iterate (s := {st | BaseStBounded r w twoPowW vM pM rM _ f.σL st}) hpres j h0)
  have hit := runUntil_inSpace (baseAdvStep_exists_done p) hinit (baseAdvStep_inSpace hB p) hdone
    hstate
  refine hit.weaken (.of_le_linear (192 * (r + 16) + 1)
    (192 * (r * (2 * (encNat (maxConstProg p)).length + 12) +
      (encNat (programPCBound p + 1)).length + 2 * (encNat (maxConstProg p)).length + 40))
    fun q => ?_)
  have hb1 := length_encBaseSt_linear_bound p q
  calc (encBaseRunIn q).length + (baseRunCap p q + baseRunCap p q) + baseRunCap p q
      = (encBaseRunIn q).length + 3 * baseRunCap p q := by ring
    _ ≤ (encBaseRunIn q).length + 3 * (64 * (r + 16) * (encBaseRunIn q).length +
          64 * (r * (2 * (encNat (maxConstProg p)).length + 12) +
            (encNat (programPCBound p + 1)).length +
            2 * (encNat (maxConstProg p)).length + 40)) := by gcongr
    _ = _ := by ring

/-! ### Public `baseRun`, `baseBody`, and `baseBody_inSpace` -/

private def baseFinish (f : HPVFrame) (s : ℕ × ℕ) (st : BaseLocalSt) : HPVBodyOut :=
  if st.status = 1 then
    (.inl ({ f with
        subPhase := st.phase, i := st.d, j := st.stepIdx,
        auxCPU := st.curCPU, auxBool := st.curWrote, auxVal := st.curVal, q := st.chkAddr },
      oracleFrame st.qTau st.qAddr 0), s)
  else if st.status = 2 then
    (.inr ⟨true, st.curWrote, st.curVal, st.curCPU⟩, s)
  else tryC2Start f s

/-- Run Base Mode's `baseAdvRun` loop from local state frame `f` while preserving header `f0`. -/
noncomputable def baseRun {B : Basis} {r : ℕ} (p : Program B r) (f0 f : HPVFrame) (s : ℕ × ℕ) :
    ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ) :=
  baseFinish f0 s (baseAdvRun p ⟨s.1, s.2, f⟩)

/-- Dispatch step for Base Mode (`kind = 0`). -/
@[expose] noncomputable def baseBody {B : Basis} {r : ℕ} (p : Program B r)
    (c : HPVFrame × Option HPVRet)
    (s : ℕ × ℕ) : ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ) :=
  let f := c.1
  if c.2.isSome then
    let ret := c.2.getD HPVRet.fail
    let adv := stepAdvanceTMMin p (s, f.auxCPU, ret.val)
    if adv.1.faulted then tryC2Start f s
    else
      let addrT := if f.subPhase = 2 then f.targetA else f.q
      let hit := adv.2.hasWrite && decide (adv.2.addr = addrT)
      let f' := { f with
        j := f.j + 1, auxCPU := adv.1,
        auxBool := if hit then true else f.auxBool,
        auxVal := if hit then adv.2.val else f.auxVal }
      baseRun p f f' s
  else if f.R ≤ f.L then
    (.inr (if f.σL.faulted then HPVRet.fail else ⟨true, false, 0, f.σL⟩), s)
  else if f.budget < 2 then
    (.inr HPVRet.fail, s)
  else
    let f0 := { f with
      subPhase := 0, i := 0, j := 0, auxCPU := f.σL, auxBool := false, auxVal := 0, q := 0 }
    baseRun p f f0 s

private lemma tryC2Start_inSpace :
    ComputableInSpaceWithOutput (fun q : HPVBodyIn => tryC2Start (bodyFrame q) (bodyScale q))
      encHPVBodyIn encHPVBodyOut hpvBodyBudget := by
  have _ := bodyFrame_inSpace
  have _ := bodyScale_inSpace
  have _ := tryC1Start_inSpace
  simp only [tryC2Start, tryC2Init, evalFrame_eq]
  space [TMCPU.defaultCPU, WriteInfo.none]

private lemma baseFinish_inSpace (st : HPVBodyIn → BaseLocalSt)
    (hst : ComputableInSpaceWithOutput st encHPVBodyIn encBaseLocalSt hpvBodyBudget) :
    ComputableInSpaceWithOutput (fun q => baseFinish (bodyFrame q) (bodyScale q) (st q))
      encHPVBodyIn encHPVBodyOut hpvBodyBudget := by
  have _ := bodyFrame_inSpace
  have _ := bodyScale_inSpace
  have _ := hst
  have _ := tryC2Start_inSpace
  space [baseFinish, oracleFrame, TMCPU.defaultCPU, WriteInfo.none]

/-- `baseBody p` is computable within `hpvBodyBudget` for any `LinearSpaceBasis B`. -/
theorem baseBody_inSpace {B : Basis} (hB : LinearSpaceBasis B) {r : ℕ} (p : Program B r) :
    ComputableInSpaceWithOutput
      (fun q : (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ) =>
        match q with | (((c, _), s), _) => baseBody p c s)
      (encProd (encProd (encProd
          (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat)) (encProd encBits encNat))
      (encProd (encSum (encProd encHPVFrame encHPVFrame) encHPVRet) (encProd encNat encNat))
      hpvBodyBudget := by
  have hadv : ComputableInSpaceWithOutput
      (fun q : HPVBodyIn => stepAdvanceTMMin p (bodyScale q, (bodyFrame q).auxCPU, (bodyRet q).val))
      encHPVBodyIn (encProd encTMCPU encWriteInfo) hpvBodyBudget := by
    refine budget_comp_linear (stepAdvanceTMMin_inSpace hB p) ?_
    have _ := bodyFrame_inSpace
    have _ := bodyScale_inSpace
    have _ := bodyRet_inSpace
    space
  let stepFrame (q : HPVBodyIn) : HPVFrame :=
    let f := bodyFrame q
    let adv := stepAdvanceTMMin p (bodyScale q, f.auxCPU, (bodyRet q).val)
    let addrT := if f.subPhase = 2 then f.targetA else f.q
    let hit := adv.2.hasWrite && decide (adv.2.addr = addrT)
    { f with
      j := f.j + 1, auxCPU := adv.1,
      auxBool := if hit then true else f.auxBool,
      auxVal := if hit then adv.2.val else f.auxVal }
  have hrun : ComputableInSpaceWithOutput
      (fun q : HPVBodyIn => baseAdvRun p ⟨(bodyScale q).1, (bodyScale q).2, stepFrame q⟩)
      encHPVBodyIn encBaseLocalSt hpvBodyBudget := by
    refine budget_comp_linear (baseAdvRun_inSpace hB p) ?_
    have _ := bodyFrame_inSpace
    have _ := bodyScale_inSpace
    have _ := hadv
    space [stepFrame]
  have hrun0 : ComputableInSpaceWithOutput
      (fun q : HPVBodyIn => baseAdvRun p ⟨(bodyScale q).1, (bodyScale q).2,
        { bodyFrame q with
          subPhase := 0, i := 0, j := 0, auxCPU := (bodyFrame q).σL,
          auxBool := false, auxVal := 0, q := 0 }⟩)
      encHPVBodyIn encBaseLocalSt hpvBodyBudget := by
    refine budget_comp_linear (baseAdvRun_inSpace hB p) ?_
    have _ := bodyFrame_inSpace
    have _ := bodyScale_inSpace
    space
  dsimp only [bodyRet] at hadv hrun
  have _ := bodyFrame_inSpace
  have _ := bodyOptRet_inSpace
  have _ := bodyScale_inSpace
  have _ := hadv
  have _ := baseFinish_inSpace _ hrun
  have _ := baseFinish_inSpace _ hrun0
  have _ := tryC2Start_inSpace
  have hmain : ComputableInSpaceWithOutput
      (fun q : HPVBodyIn => baseBody p (bodyFrame q, bodyOptRet q) (bodyScale q))
      encHPVBodyIn encHPVBodyOut hpvBodyBudget := by
    space [baseBody, baseRun, HPVRet.fail]
  exact hmain.of_enc_eq fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, ⟨_, _⟩⟩ => rfl

/-! ### Step-unfolding lemmas for `baseRun` -/

private lemma baseAdvRun_step {B : Basis} {r : ℕ} (p : Program B r) {w twoPowW : ℕ}
    {f f' : HPVFrame}
    (hst : baseAdvStep p (BaseLocalSt.ofFrame w twoPowW f) = BaseLocalSt.ofFrame w twoPowW f') :
    baseAdvRun p ⟨w, twoPowW, f⟩ = baseAdvRun p ⟨w, twoPowW, f'⟩ := by
  unfold baseAdvRun
  rw [runUntil_of_not_done (by simp [baseAdvDone, BaseLocalSt.ofFrame]), hst]

private lemma baseAdvRun_term {B : Basis} {r : ℕ} (p : Program B r) {w twoPowW : ℕ} {f : HPVFrame}
    {st1 : BaseLocalSt} (hst : baseAdvStep p (BaseLocalSt.ofFrame w twoPowW f) = st1)
    (hd1 : baseAdvDone st1 = true) :
    baseAdvRun p ⟨w, twoPowW, f⟩ = st1 := by
  unfold baseAdvRun
  rw [runUntil_term (by simp [baseAdvDone, BaseLocalSt.ofFrame]) (hst ▸ hd1), hst]

private lemma baseAdvStep_eq_body {B : Basis} {r : ℕ} (p : Program B r) (f : HPVFrame)
    (s : ℕ × ℕ) (hp : f.subPhase ≤ 2) (hLR : f.L < f.R) (hi : f.i ≤ f.R - f.L)
    (hi2 : f.subPhase ≠ 2 → f.i < f.R - f.L)
    (hj : f.j ≤ if f.subPhase = 2 then f.R - f.L else f.i) :
    let st0 := BaseLocalSt.ofFrame s.1 s.2 f
    baseAdvStep p st0 =
      baseAdvStepBody p st0 (if f.subPhase = 2 then f.R - f.L else f.i) := by
  intro st0
  have h0 : ¬ st0.status ≠ 0 := by
    dsimp only [st0, BaseLocalSt.ofFrame]
    omega
  have h1 : ¬ (2 < st0.phase ∨ st0.R ≤ st0.L ∨ st0.R - st0.L < st0.d ∨
      (if st0.phase = 2 then st0.R - st0.L else st0.d) < st0.stepIdx) := by
    by_cases hph2 : f.subPhase = 2
    · simp only [st0, BaseLocalSt.ofFrame, hph2, ↓reduceIte] at hj ⊢
      omega
    · simp only [st0, BaseLocalSt.ofFrame, hph2, ↓reduceIte] at hj ⊢
      omega
  have h2 : ¬ (st0.phase ≠ 2 ∧ st0.R - st0.L ≤ st0.d) := by
    dsimp only [st0, BaseLocalSt.ofFrame]
    exact fun ⟨hne, hle⟩ => absurd (hi2 hne) (not_lt.mpr hle)
  unfold baseAdvStep
  dsimp only
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]
  rfl

private lemma baseRun_step_fault {B : Basis} {r : ℕ} (p : Program B r) (f0 f : HPVFrame)
    (s : ℕ × ℕ)
    (hstep : baseAdvStep p (BaseLocalSt.ofFrame s.1 s.2 f) =
      { BaseLocalSt.ofFrame s.1 s.2 f with status := 3 }) :
    baseRun p f0 f s = tryC2Start f0 s := by
  unfold baseRun
  rw [baseAdvRun_term p hstep (by simp [baseAdvDone])]
  simp [baseFinish]

private lemma baseRun_step_nextD {B : Basis} {r : ℕ} (p : Program B r) (f0 f : HPVFrame)
    (s : ℕ × ℕ)
    (hstep : baseAdvStep p (BaseLocalSt.ofFrame s.1 s.2 f) =
      baseAdvNextD (BaseLocalSt.ofFrame s.1 s.2 f)) :
    baseRun p f0 f s =
      if f.i + 1 < f.R - f.L then
        baseRun p f0 { f with
          subPhase := 0, i := f.i + 1, j := 0, auxCPU := f.σL,
          auxBool := false, auxVal := 0 } s
      else
        baseRun p f0 { f with
          subPhase := 2, j := 0, auxCPU := f.σL, auxBool := false,
          auxVal := 0, q := f.targetA } s := by
  unfold baseRun
  by_cases hi1 : f.i + 1 < f.R - f.L
  · rw [ite_eq_left hi1]
    have hst : baseAdvStep p (BaseLocalSt.ofFrame s.1 s.2 f) =
        BaseLocalSt.ofFrame s.1 s.2 { f with
          subPhase := 0, i := f.i + 1, j := 0, auxCPU := f.σL,
          auxBool := false, auxVal := 0 } := by
      rw [hstep]
      simp [baseAdvNextD, BaseLocalSt.ofFrame, hi1]
    exact congrArg (baseFinish f0 s) (baseAdvRun_step p hst)
  · rw [ite_eq_right hi1]
    have hst : baseAdvStep p (BaseLocalSt.ofFrame s.1 s.2 f) =
        BaseLocalSt.ofFrame s.1 s.2 { f with
          subPhase := 2, j := 0, auxCPU := f.σL, auxBool := false,
          auxVal := 0, q := f.targetA } := by
      rw [hstep]
      simp [baseAdvNextD, BaseLocalSt.ofFrame, hi1]
    exact congrArg (baseFinish f0 s) (baseAdvRun_step p hst)

/-- Unfolding `baseRun` when `f.j < lim`. -/
theorem baseRun_step_lt {B : Basis} {r : ℕ} (p : Program B r) (f0 f : HPVFrame) (s : ℕ × ℕ)
    (hp : f.subPhase ≤ 2) (hLR : f.L < f.R) (hi : f.i ≤ f.R - f.L)
    (hi2 : f.subPhase ≠ 2 → f.i < f.R - f.L)
    (hj : f.j < if f.subPhase = 2 then f.R - f.L else f.i) :
    baseRun p f0 f s =
      let sq := stepQueryTM p f.auxCPU
      if sq.isSome then
        (.inl ({ f0 with
            subPhase := f.subPhase, i := f.i, j := f.j, auxCPU := f.auxCPU,
            auxBool := f.auxBool, auxVal := f.auxVal, q := f.q },
          oracleFrame (f.L + f.j) (sq.getD 0) 0), s)
      else
        let adv := stepAdvanceTMMin p (s, f.auxCPU, 0)
        if adv.1.faulted then tryC2Start f0 s
        else
          let addrT := if f.subPhase = 2 then f.targetA else f.q
          let hit := adv.2.hasWrite && decide (adv.2.addr = addrT)
          baseRun p f0 { f with
            j := f.j + 1, auxCPU := adv.1,
            auxBool := if hit then true else f.auxBool,
            auxVal := if hit then adv.2.val else f.auxVal } s := by
  have hstep := baseAdvStep_eq_body p f s hp hLR hi hi2 hj.le
  by_cases hsq : (stepQueryTM p f.auxCPU).isSome = true
  · unfold baseRun
    rw [baseAdvRun_term p (st1 := { BaseLocalSt.ofFrame s.1 s.2 f with
          status := 1, qTau := f.L + f.j, qAddr := (stepQueryTM p f.auxCPU).getD 0 })
      (by
        rw [hstep]
        simp [baseAdvStepBody, BaseLocalSt.ofFrame, hj, hsq])
      (by simp [baseAdvDone])]
    simp [baseFinish, BaseLocalSt.ofFrame, hsq]
  · simp only [hsq, Bool.false_eq_true, ↓reduceIte]
    by_cases hflt : (stepAdvanceTMMin p (s, f.auxCPU, 0)).1.faulted = true
    · rw [ite_eq_left hflt]
      refine baseRun_step_fault p f0 f s ?_
      rw [hstep]
      simp [baseAdvStepBody, BaseLocalSt.ofFrame, hj, hsq, hflt]
    · rw [ite_eq_right hflt]
      unfold baseRun
      refine congrArg (baseFinish f0 s) (baseAdvRun_step p ?_)
      rw [hstep]
      rcases s with ⟨w, twoPowW⟩
      simp only [baseAdvStepBody, BaseLocalSt.ofFrame, hj, hsq, hflt,
        Bool.false_eq_true, ↓reduceIte]
      rfl

private lemma baseAdvStep_eq_body_lt2 {B : Basis} {r : ℕ} (p : Program B r) (f : HPVFrame)
    (s : ℕ × ℕ) (hp : f.subPhase < 2) (hLR : f.L < f.R) (hi : f.i < f.R - f.L)
    (hj : f.j = f.i) :
    baseAdvStep p (BaseLocalSt.ofFrame s.1 s.2 f) =
      baseAdvStepBody p (BaseLocalSt.ofFrame s.1 s.2 f) f.i := by
  have hne : f.subPhase ≠ 2 := by omega
  simpa only [hne, ↓reduceIte] using
    baseAdvStep_eq_body p f s (by omega) hLR hi.le (fun _ => hi) (by simp [hne, hj])

/-- Unfolding `baseRun` at `f.j = lim` in `subPhase = 0`. -/
theorem baseRun_step_phase0 {B : Basis} {r : ℕ} (p : Program B r) (f0 f : HPVFrame) (s : ℕ × ℕ)
    (hp : f.subPhase = 0) (hLR : f.L < f.R) (hi : f.i < f.R - f.L) (hj : f.j = f.i) :
    baseRun p f0 f s =
      if f.auxCPU.faulted then tryC2Start f0 s
      else
        let sq := stepQueryTM p f.auxCPU
        if sq.isSome then
          baseRun p f0 { f with
            subPhase := 1, j := 0, auxCPU := f.σL, auxBool := false,
            auxVal := 0, q := sq.getD 0 } s
        else if f.i + 1 < f.R - f.L then
          baseRun p f0 { f with
            i := f.i + 1, j := 0, auxCPU := f.σL, auxBool := false,
            auxVal := 0 } s
        else
          baseRun p f0 { f with
            subPhase := 2, j := 0, auxCPU := f.σL, auxBool := false,
            auxVal := 0, q := f.targetA } s := by
  have hstep := baseAdvStep_eq_body_lt2 p f s (by omega) hLR hi hj
  by_cases hflt : f.auxCPU.faulted = true
  · rw [ite_eq_left hflt]
    refine baseRun_step_fault p f0 f s ?_
    rw [hstep]
    simp [baseAdvStepBody, BaseLocalSt.ofFrame, hp, hj, hflt]
  · simp only [hflt, Bool.false_eq_true, ↓reduceIte]
    by_cases hsq : (stepQueryTM p f.auxCPU).isSome = true
    · rw [ite_eq_left hsq]
      unfold baseRun
      refine congrArg (baseFinish f0 s) (baseAdvRun_step p ?_)
      rw [hstep]
      simp [baseAdvStepBody, BaseLocalSt.ofFrame, hp, hj, hflt, hsq]
    · simp only [hsq, Bool.false_eq_true, ↓reduceIte]
      have hnd := baseRun_step_nextD p f0 f s (by
        rw [hstep]
        simp [baseAdvStepBody, BaseLocalSt.ofFrame, hp, hj, hflt, hsq])
      have hsame : { f with
          subPhase := 0, i := f.i + 1, j := 0, auxCPU := f.σL,
          auxBool := false, auxVal := 0 } =
          { f with i := f.i + 1, j := 0, auxCPU := f.σL, auxBool := false, auxVal := 0 } := by
        cases f
        simp only at hp
        subst hp
        rfl
      simpa only [hsame] using hnd

/-- Unfolding `baseRun` at `f.j = lim` in `subPhase = 1`. -/
theorem baseRun_step_phase1 {B : Basis} {r : ℕ} (p : Program B r) (f0 f : HPVFrame) (s : ℕ × ℕ)
    (hp : f.subPhase = 1) (hLR : f.L < f.R) (hi : f.i < f.R - f.L) (hj : f.j = f.i) :
    baseRun p f0 f s =
      if f.auxCPU.faulted || f.auxBool then tryC2Start f0 s
      else if f.i + 1 < f.R - f.L then
        baseRun p f0 { f with
          subPhase := 0, i := f.i + 1, j := 0, auxCPU := f.σL,
          auxBool := false, auxVal := 0 } s
      else
        baseRun p f0 { f with
          subPhase := 2, j := 0, auxCPU := f.σL, auxBool := false,
          auxVal := 0, q := f.targetA } s := by
  have hstep := baseAdvStep_eq_body_lt2 p f s (by omega) hLR hi hj
  by_cases hbad : (f.auxCPU.faulted || f.auxBool) = true
  · rw [ite_eq_left hbad]
    refine baseRun_step_fault p f0 f s ?_
    rw [hstep]
    simp [baseAdvStepBody, BaseLocalSt.ofFrame, hp, hj, hbad]
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
    refine baseRun_step_nextD p f0 f s ?_
    rw [hstep]
    simp [baseAdvStepBody, BaseLocalSt.ofFrame, hp, hj, hbad]

/-- Unfolding `baseRun` at `f.j = f.R - f.L` in `subPhase = 2`. -/
theorem baseRun_step_phase2 {B : Basis} {r : ℕ} (p : Program B r) (f0 f : HPVFrame) (s : ℕ × ℕ)
    (hp : f.subPhase = 2) (hLR : f.L < f.R) (hi : f.i ≤ f.R - f.L) (hj : f.j = f.R - f.L) :
    baseRun p f0 f s =
      if f.auxCPU.faulted then tryC2Start f0 s
      else (.inr ⟨true, f.auxBool, f.auxVal, f.auxCPU⟩, s) := by
  have hstep : baseAdvStep p (BaseLocalSt.ofFrame s.1 s.2 f) =
      baseAdvStepBody p (BaseLocalSt.ofFrame s.1 s.2 f) (f.R - f.L) := by
    have h := baseAdvStep_eq_body p f s (by omega) hLR hi
      (fun hne => absurd hp hne) (by simp [hp, hj])
    simpa only [hp, ↓reduceIte] using h
  by_cases hflt : f.auxCPU.faulted = true
  · rw [ite_eq_left hflt]
    refine baseRun_step_fault p f0 f s ?_
    rw [hstep]
    simp [baseAdvStepBody, BaseLocalSt.ofFrame, hp, hj, hflt]
  · unfold baseRun
    rw [baseAdvRun_term p (st1 := { BaseLocalSt.ofFrame s.1 s.2 f with status := 2 })
      (by
        rw [hstep]
        simp [baseAdvStepBody, BaseLocalSt.ofFrame, hp, hj, hflt]) (by simp [baseAdvDone])]
    simp [baseFinish, BaseLocalSt.ofFrame, hflt]

/-- `tryC2Start` ignores local execution fields overwritten on mode entry. -/
theorem baseLocal_tryC2_eq (f0 f : HPVFrame) (s : ℕ × ℕ) :
    tryC2Start { f0 with
        subPhase := f.subPhase, i := f.i, j := f.j, auxCPU := f.auxCPU,
        auxBool := f.auxBool, auxVal := f.auxVal, q := f.q } s = tryC2Start f0 s := by
  simp [tryC2Start, tryC2Init, tryC1Start, tryC1Init]

/-- `baseRun` ignores `f0`'s local execution fields when continuing with `f'`. -/
theorem baseRun_with_eq {B : Basis} {r : ℕ} (p : Program B r) (f0 f f' : HPVFrame) (s : ℕ × ℕ) :
    baseRun p { f0 with
      subPhase := f.subPhase, i := f.i, j := f.j, auxCPU := f.auxCPU,
      auxBool := f.auxBool, auxVal := f.auxVal, q := f.q } f' s = baseRun p f0 f' s := by
  have htry := baseLocal_tryC2_eq f0 f s
  unfold baseRun baseFinish
  split_ifs
  · rfl
  · rfl
  · exact htry

end Cslib.WordRAM.HPV
