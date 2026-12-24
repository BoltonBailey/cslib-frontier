/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Space.LangeMcKenzieTapp.Machine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Deterministic

/-!
# Unconditional Global Reversibility of the Lange–McKenzie–Tapp Machine

Proves that `lmtTM M emptyAns` is unconditionally globally reversible (`lmtTM_isReversible`) for
every `(k + 1)`-tape binary `MultiTapeTM` `M` and empty-input answer `emptyAns`
[LangeMcKenzieTapp2000]:

1. **Deterministic move vectors (`lmtTargetMoves`, `lmtTM_moves_eq`)**: every incoming transition
   to a target state `st'` performs a unique, state-determined input-head and work-head move vector.
2. **Exact local inversion (`lmtTargetPre`, `lmtTM_pre_eq`)**: given `(st', out, inp, postW)`, the
   pre-state and pre-write work symbols `(q, w)` are uniquely recovered with zero error states.
3. **Unconditional non-clamping (`LmtInv`, `lmtTM_noInputClamp`)**: an inductive invariant on
   reachable configurations (relying on `bdWeakQ_forward` and `bdWeakQ_backward`) ensures no step
   ever clamps the input head against the sentinels on any input (empty or non-empty, halting or
   diverging).

## Main results

* `Cslib.Complexity.LangeMcKenzieTapp.lmtTM_runFrom_nil`: exact 2-step execution of `lmtTM` on the
  empty input `[]`.
* `Cslib.Complexity.LangeMcKenzieTapp.lmtTM_output_none_of_isSome`: running transitions of
  `lmtTM M emptyAns` emit no output.
* `Cslib.Complexity.LangeMcKenzieTapp.lmtTM_isReversible`: `(lmtTM M emptyAns).IsReversible`.

## Implementation notes

* The action-shape move-vector identities (`moves_pairWorkAction`, `moves_pairWorkAction_zero`) are
  factored as private lemmas so `lmtTM_moves_eq` dispatches cleanly across `LmtState` constructors.
* `LmtInv` uses `LmtStep.action` and `BackwardSafe`'s named fields (`neg_noClamp`, `fwd_noClamp`,
  `move_cancel`, `bdWeakQ_pre`), avoiding tuple-projection chains.

## References

* [K.-J. Lange, P. McKenzie, A. Tapp, *Reversible Space Equals Deterministic Space*, JCSS
  60(2):354–367, 2000][LangeMcKenzieTapp2000]
-/

public section

namespace Cslib.Complexity.LangeMcKenzieTapp

open _root_.Turing _root_.Turing.MultiTapeTM

section MoveVectors

variable {K k : ℕ} {State : Type} [Fintype State]

private def singleMoveVec (i : Fin K) (d : SignType) : Fin (K + K) → SignType :=
  let mv : Fin K → SignType := fun j => if j = i then d else 0
  Fin.addCases mv mv

private def lockstepMoveVec (dW : Fin K → SignType) : Fin (K + K) → SignType :=
  Fin.addCases dW dW

private theorem moves_pairWorkAction (dIn : SignType)
    (dA mA : Fin K → Option (Option Bool) × SignType) :
    (dIn, fun j => (pairWorkAction dA mA j).2) =
      (dIn, Fin.addCases (fun i => (dA i).2) (fun i => (mA i).2)) :=
  Prod.ext rfl (funext fun j => by
    rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp only [pairWorkAction_castAdd, Fin.addCases_left]
    · simp only [pairWorkAction_natAdd, Fin.addCases_right])

private theorem moves_pairWorkAction_zero (dIn : SignType)
    (dA mA : Fin K → Option (Option Bool) × SignType)
    (hd : ∀ i, (dA i).2 = 0) (hm : ∀ i, (mA i).2 = 0) :
    (dIn, fun j => (pairWorkAction dA mA j).2) = (dIn, fun _ => 0) :=
  Prod.ext rfl (funext fun j => by
    rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp only [pairWorkAction_castAdd, hd]
    · simp only [pairWorkAction_natAdd, hm])

private noncomputable def lmtTargetMoves (M : MultiTapeTM (k + 1) Bool State) :
    Option (LmtState (k + 1) State M) → SignType × (Fin ((k + 1) + (k + 1)) → SignType)
  | some (.peekTest _) => (0, singleMoveVec 0 .pos)
  | some (.scanEnter (.invRetTrue i none)) =>
    if i = Fin.last k then (0, singleMoveVec 0 .neg) else (0, fun _ => 0)
  | some (.scanEnter (.extRetL i)) => (0, singleMoveVec i .pos)
  | some (.scanEnter (.extRetR i)) => (0, singleMoveVec i .neg)
  | some (.scanEnter (.cbGoL i _)) =>
    if i = 0 then (1, fun _ => 0) else (0, fun _ => 0)
  | some (.scanTest id) => (0, singleMoveVec (scanTape id) (scanDir id))
  | some (.chk1Test _) | some (.inv1Test _) => (-1, fun _ => 0)
  | some (.inv0 _) => (1, fun _ => 0)
  | some (.afterMoveFwd r _) =>
    let act := r.action M
    (act.inputTape, lockstepMoveVec (fun i => (act.workTapes i).2))
  | some (.fromProbe r _) =>
    let act := r.action M
    (-act.inputTape, lockstepMoveVec (fun i => -(act.workTapes i).2))
  | _ => (0, fun _ => 0)

private theorem lmtTargetMoves_scanExit (M : MultiTapeTM (k + 1) Bool State)
    (id : ScanId (k + 1)) : lmtTargetMoves M (some (scanExit M id)) = (0, fun _ => 0) := by
  cases id with
  | extGoR _ | extRetL _ | extGoL _ | cbGoL _ _ | cbScanR _ _ | cbRetFalseL _ _
  | cbRetFalseR _ _ | invRetTrue _ _ | invRetFalseR _ _ | invRetFalseL _ _ | invScanL _ _ =>
    rfl
  | extRetR i =>
    dsimp only [scanExit]
    split_ifs <;> rfl
  | cbRetTrue i f =>
    dsimp only [scanExit]
    split_ifs with h
    · have hne0 : (⟨i.val + 1, h⟩ : Fin (k + 1)) ≠ 0 := Fin.ne_of_val_ne (Nat.succ_ne_zero _)
      simp only [lmtTargetMoves, hne0, ↓reduceIte]
    · rfl
  | invGoR i f =>
    dsimp only [scanExit]
    split_ifs with h
    · cases f with
      | some _ => rfl
      | none =>
        have hlt := i.isLt
        have hneLast : (⟨i.val - 1, by omega⟩ : Fin (k + 1)) ≠ Fin.last k :=
          Fin.ne_of_val_ne (by
            rw [Fin.val_last]
            dsimp only
            omega)
        simp only [lmtTargetMoves, hneLast, ↓reduceIte]
    · rfl

private theorem lmtTM_moves_eq (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    (q : LmtState (k + 1) State M) (inp : Option Bool)
    (w : Fin ((k + 1) + (k + 1)) → Option Bool) :
    (((lmtTM M emptyAns).tr q inp w).inputTape,
      fun i => (((lmtTM M emptyAns).tr q inp w).workTapes i).2) =
      lmtTargetMoves M ((lmtTM M emptyAns).tr q inp w).state := by
  simp only [lmtTM_tr]
  cases q with
  | boot => cases inp <;> simp only [lmtTr, noopAct, lmtTargetMoves]
  | tourDone ans =>
    cases inp with
    | none =>
      dsimp only [lmtTr]
      split_ifs <;> simp only [noopAct, lmtTargetMoves]
    | some _ => simp only [lmtTr, noopAct, lmtTargetMoves]
  | haltFinal _ => rfl
  | bootMark | extMarkR _ | extMarkL _ | chk1StepL _ | inv1StepL _ | chk1BackUp _ =>
    exact moves_pairWorkAction_zero _ _ _ (fun _ => rfl) (fun _ => rfl)
  | peekStartR _ | extStepR _ | extStepL _ | scanMove _ | moveFwd _ _ | moveBack _ _ =>
    exact moves_pairWorkAction _ _ _
  | peekBackL =>
    simp only [lmtTr, singleMoveAct, lmtTargetMoves, ↓reduceIte]
    exact moves_pairWorkAction 0 _ _
  | chk1BackTrue _ =>
    simp only [lmtTr, lockstepMoveAct, lmtTargetMoves, ↓reduceIte]
    exact moves_pairWorkAction_zero 1 _ _ (fun _ => rfl) (fun _ => rfl)
  | peekTest _ | cbSplitIn _ _ | invMergeT _ _ | invMergeF _ _ | chk0 _ | inv0 _
  | chk1Test _ | inv1Test _ | fromUp _ _ | fromProbe _ _ | afterMoveFwd _ _ =>
    dsimp only [lmtTr]
    split_ifs <;> simp only [noopAct, lmtTargetMoves]
  | scanEnter id | scanTest id =>
    dsimp only [lmtTr]
    split_ifs <;> first
      | exact (lmtTargetMoves_scanExit M id).symm
      | simp only [noopAct, lmtTargetMoves]
  | atCInit f => cases f <;> simp only [lmtTr, noopAct, lmtTargetMoves]
  | atChild q idx f =>
    dsimp only [lmtTr]
    split_ifs
    · simp only [noopAct, lmtTargetMoves]
    · simp only [noopAct, lmtTargetMoves]
    · exact moves_pairWorkAction_zero 0 _ _ (fun _ => rfl) (fun _ => rfl)
    · cases q <;> simp only [noopAct, lmtTargetMoves]
  | enterChild r f =>
    dsimp only [lmtTr]
    split_ifs
    · cases r.state <;> exact moves_pairWorkAction_zero 0 _ _ (fun _ => rfl) (fun _ => rfl)
    · simp only [noopAct, lmtTargetMoves]

end MoveVectors

/-! ### Local inverse witness `lmtTargetPre` -/

section LocalInverse

variable {k : ℕ} {State : Type} [Fintype State]

open scoped Classical in
/-- Exact inverse of `lmtTr`: given `(nextState, output, inp, postW)`, recovers `(q, w)`. -/
private noncomputable def lmtTargetPre (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    (st' : Option (LmtState (k + 1) State M)) (out : Option Bool) (inp : Option Bool)
    (postW : Fin ((k + 1) + (k + 1)) → Option Bool) :
    LmtState (k + 1) State M × (Fin ((k + 1) + (k + 1)) → Option Bool) :=
  let exitPre (id : ScanId (k + 1)) : LmtState (k + 1) State M :=
    let i := scanTape id
    if scanKeep id (wMark postW i) (wData postW i) then .scanEnter id else .scanTest id
  match st' with
  | none => (.haltFinal (out.getD false), postW)
  | some .boot =>
    let isExt : Bool := decide (wMark postW 0 = some false)
    (.peekTest (!isExt), postW)
  | some .bootMark =>
    match inp with
    | some _ => (.boot, postW)
    | none => (.tourDone emptyAns, postW)
  | some (.tourDone ans) => (.atCInit (some ans), postW)
  | some (.haltFinal ans) =>
    match inp with
    | none => if ans = emptyAns then (.boot, postW) else (.tourDone ans, postW)
    | some _ => (.tourDone ans, postW)
  | some (.peekStartR false) =>
    (.bootMark, Fin.addCases (wData postW) (fun i => cycleOptBoolInv (wMark postW i)))
  | some (.peekStartR true) => (exitPre (.extRetR (Fin.last k)), postW)
  | some (.peekTest b) => (.peekStartR b, postW)
  | some .peekBackL =>
    let isExt : Bool := decide (wMark postW 0 = some false)
    (.peekTest isExt, postW)
  | some (.extMarkR i) => (exitPre (.extGoR i), postW)
  | some (.extStepR i) =>
    (.extMarkR i,
      Fin.addCases (wData postW) (fun j => if j = i then cycleOptBool (wMark postW j)
        else wMark postW j))
  | some (.extMarkL i) => (exitPre (.extGoL i), postW)
  | some (.extStepL i) =>
    (.extMarkL i,
      Fin.addCases (wData postW) (fun j => if j = i then cycleOptBool (wMark postW j)
        else wMark postW j))
  | some (.scanMove id) =>
    let i := scanTape id
    (if scanKeep id (wMark postW i) (wData postW i) then .scanTest id else .scanEnter id, postW)
  | some (.scanTest id) => (.scanMove id, postW)
  | some (.scanEnter id) =>
    match id with
    | .extGoR i =>
      if h : i.val = 0 then (.atCInit none, postW)
      else (exitPre (.extRetR ⟨i.val - 1, by omega⟩), postW)
    | .extRetL i => (.extStepR i, postW)
    | .extGoL i => (exitPre (.extRetL i), postW)
    | .extRetR i => (.extStepL i, postW)
    | .cbGoL i f =>
      if h : i.val = 0 then (.chk1BackTrue f, postW)
      else (exitPre (.cbRetTrue ⟨i.val - 1, by omega⟩ f), postW)
    | .cbScanR i f => (exitPre (.cbGoL i f), postW)
    | .cbRetTrue i f =>
      (if (wMark postW i).isNone then .cbSplitIn i f else .invMergeT i f, postW)
    | .cbRetFalseL i f =>
      (if (wMark postW i).isNone then .invMergeF i f else .cbSplitIn i f, postW)
    | .cbRetFalseR i f => (exitPre (.cbRetFalseL i f), postW)
    | .invRetTrue i f =>
      if h : i.val + 1 < k + 1 then (exitPre (.invGoR ⟨i.val + 1, h⟩ f), postW)
      else (.peekBackL, postW)
    | .invRetFalseR i f => (exitPre (.cbRetFalseR i f), postW)
    | .invRetFalseL i f => (exitPre (.invRetFalseR i f), postW)
    | .invScanL i f =>
      (if (wMark postW i).isNone then .invMergeT i f else .invMergeF i f, postW)
    | .invGoR i f => (exitPre (.invScanL i f), postW)
  | some (.cbSplitIn i f) => (exitPre (.cbScanR i f), postW)
  | some (.invMergeT i f) => (exitPre (.invRetTrue i f), postW)
  | some (.invMergeF i f) => (exitPre (.invRetFalseL i f), postW)
  | some (.chk0 f) =>
    if hok : lmtInpOk (.init : PaddedBdState State) inp = true then
      let r : LmtStep (k + 1) State := ⟨.init, inp, wData postW, hok⟩
      (.enterChild r f, Fin.addCases (lmtPostWork M r) (wMark postW))
    else (.atChild .init (initZeroIdx M) f, postW)
  | some (.inv0 f) => (.chk1BackUp f, postW)
  | some (.chk1StepL f) => (if atOriginBool postW then .chk0 f else .inv0 f, postW)
  | some (.inv1StepL f) => (exitPre (.invGoR 0 f), postW)
  | some (.chk1Test f) => (.chk1StepL f, postW)
  | some (.inv1Test f) => (.inv1StepL f, postW)
  | some (.chk1BackTrue f) => (if inp.isNone then .chk1Test f else .inv1Test f, postW)
  | some (.chk1BackUp f) => (if inp.isNone then .inv1Test f else .chk1Test f, postW)
  | some (.atCInit f) => (exitPre (.cbRetTrue (Fin.last k) f), postW)
  | some (.atChild q idx f) =>
    if hinit : q = .init then (if atOriginBool postW then .inv0 f else .chk0 f, postW)
    else if h0 : idx.val = 0 then
      if hok : lmtInpOk q inp = true then
        let r : LmtStep (k + 1) State := ⟨q, inp, wData postW, hok⟩
        (.enterChild r f, Fin.addCases (lmtPostWork M r) (wMark postW))
      else
        (.atChild q ⟨(inSteps M q).length, Nat.lt_succ_self _⟩ (toggleIfHalt q f), postW)
    else
      let r := (inSteps M q)[idx.val - 1]'(Nat.sub_lt_right_of_lt_add (Nat.pos_of_ne_zero h0)
        idx.isLt)
      if inFenceBool postW then (.afterMoveFwd r f, postW)
      else (.atChild q ⟨idx.val - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero h0)
        Nat.zero_lt_one) (Nat.le_of_lt idx.isLt)⟩ f, postW)
  | some (.fromUp r f) =>
    if inp = r.input ∧ ∀ i : Fin (k + 1), wData postW i = lmtPostWork M r i then
      (.atChild r.state ⟨(inSteps M r.state).length, Nat.lt_succ_self _⟩ f,
        Fin.addCases r.work (wMark postW))
    else (.enterChild r f, postW)
  | some (.moveFwd r f) =>
    (if probeMatchBool M r inp postW then .fromUp r f else .fromProbe r f, postW)
  | some (.afterMoveFwd r f) => (.moveFwd r f, postW)
  | some (.moveBack r f) =>
    if inFenceBool postW then
      let q' := lmtStepNext M r
      let j := stepIdx M r
      (.atChild q' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ f, postW)
    else (.afterMoveFwd r f, postW)
  | some (.fromProbe r f) => (.moveBack r f, postW)
  | some (.enterChild r f) =>
    (if probeMatchBool M r inp postW then .fromProbe r f else .fromUp r f, postW)

private theorem lmtTargetPre_scanExit (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    (inp : Option Bool) (w : Fin ((k + 1) + (k + 1)) → Option Bool) (id : ScanId (k + 1))
    (isTest : Bool) (hk : scanKeep id (wMark w (scanTape id)) (wData w (scanTape id)) = !isTest) :
    lmtTargetPre M emptyAns (some (scanExit M id)) none inp w =
      (if isTest then .scanTest id else .scanEnter id, w) := by
  cases id with
  | extGoR i | extRetL i | extGoL i | cbGoL i _ | cbScanR i _ | cbRetFalseL i _
  | cbRetFalseR i _ | invRetTrue i _ | invRetFalseR i _ | invRetFalseL i _ | invScanL i _ =>
    cases isTest <;>
      simp only [scanExit, lmtTargetPre, hk, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
  | extRetR i | cbRetTrue i _ =>
    dsimp only [scanExit]
    by_cases h : i.val + 1 < k + 1
    · rw [dite_eq_left h]
      have hne0 : (⟨i.val + 1, h⟩ : Fin (k + 1)).val ≠ 0 := Nat.succ_ne_zero _
      have hsub : (⟨(⟨i.val + 1, h⟩ : Fin (k + 1)).val - 1, by omega⟩ : Fin (k + 1)) = i :=
        Fin.ext (Nat.add_sub_cancel _ 1)
      dsimp only [lmtTargetPre]
      rw [dite_eq_right hne0, hsub]
      cases isTest <;> simp [hk]
    · rw [dite_eq_right h]
      have hlt := i.isLt
      obtain rfl : i = Fin.last k := Fin.ext (by
        rw [Fin.val_last]
        omega)
      cases isTest <;> simp [lmtTargetPre, hk]
  | invGoR i f =>
    dsimp only [scanExit]
    by_cases h : 0 < i.val
    · rw [dite_eq_left h]
      have hlt : (⟨i.val - 1, by omega⟩ : Fin (k + 1)).val + 1 < k + 1 :=
        (Nat.sub_add_cancel h).symm ▸ i.isLt
      have hadd : (⟨(⟨i.val - 1, by omega⟩ : Fin (k + 1)).val + 1, hlt⟩ : Fin (k + 1)) = i :=
        Fin.ext (Nat.sub_add_cancel h)
      dsimp only [lmtTargetPre]
      rw [dite_eq_left hlt, hadd]
      cases isTest <;> simp [hk]
    · rw [dite_eq_right h]
      obtain rfl : i = 0 := Fin.ext (by
        rw [Fin.val_zero]
        omega)
      cases isTest <;> simp [lmtTargetPre, hk]

private theorem lmtTM_pre_eq_atChild (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    (q : PaddedBdState State) (idx : Fin ((inSteps M q).length + 1)) (f : Option Bool)
    (inp : Option Bool) (w : Fin ((k + 1) + (k + 1)) → Option Bool) :
    lmtTargetPre M emptyAns (lmtTr M emptyAns (.atChild q idx f) inp w).state
      (lmtTr M emptyAns (.atChild q idx f) inp w).output inp
      (fun i => ((lmtTr M emptyAns (.atChild q idx f) inp w).workTapes i).1.getD (w i)) =
      (.atChild q idx f, w) := by
  dsimp only [lmtTr]
  by_cases hlt : idx.val < (inSteps M q).length
  · rw [dite_eq_left hlt]
    set r := (inSteps M q)[idx.val]'hlt
    cases hf : inFenceBool w with
    | true =>
      simp only [↓reduceIte, noopAct, Option.getD_none, lmtTargetPre, hf]
      exact Prod.ext (atChild_congr ((mem_inSteps M q r).mp (List.getElem_mem hlt))
        (stepIdx_getElem M q ⟨idx.val, hlt⟩)) rfl
    | false =>
      have hne_init : q ≠ .init := fun hi => by simp [hi, inSteps_init] at hlt
      simp only [Bool.false_eq_true, ↓reduceIte, noopAct, Option.getD_none, lmtTargetPre]
      rw [dite_eq_right hne_init, dite_eq_right (Nat.succ_ne_zero _)]
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, Fin.eta]
  · rw [dite_eq_right hlt]
    have hidx_eq : idx = ⟨(inSteps M q).length, Nat.lt_succ_self _⟩ :=
      Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ idx.isLt) (Nat.le_of_not_lt hlt))
    by_cases hok : lmtInpOk q inp = true
    · rw [dite_eq_left hok]
      let r : LmtStep (k + 1) State := ⟨q, inp, wData w, hok⟩
      have hmat : inp = inp ∧ ∀ i : Fin (k + 1),
          wData (fun j => (pairWorkAction
            (fun m => (((paddedBoundaryTr M q inp (wData w)).workTapes m).1, (0 : SignType)))
            (fun _ => (none, (0 : SignType))) j).1.getD (w j)) i =
          lmtPostWork M r i :=
        ⟨rfl, fun i => by simp [wData, pairWorkAction_castAdd, lmtPostWork, LmtStep.action, r]⟩
      dsimp only [dataWriteAct, lmtTargetPre]
      rw [ite_eq_left hmat]
      refine Prod.ext (by rw [hidx_eq]) (funext fun j => ?_)
      rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · simp [wData]
      · simp [pairWorkAction_addNat, fin_addCases_addNat, wMark]
    · rw [dite_eq_right hok]
      cases q with
      | init =>
        simp only [noopAct, Option.getD_none, lmtTargetPre]
        rw [dite_eq_right hok]
        have hi0 : idx = initZeroIdx M := Fin.ext (by
          have hidx_lt := idx.isLt
          simp only [inSteps_init, List.length_nil] at hidx_lt
          omega)
        exact Prod.ext (congrArg (fun x => LmtState.atChild _ x f) hi0.symm) rfl
      | halt _ _ | run _ _ _ | checkBd _ _ _ =>
        dsimp only [noopAct, Option.getD_none, lmtTargetPre]
        rw [dite_eq_right (fun h => nomatch h), dite_eq_left rfl, dite_eq_right hok]
        simp [toggleIfHalt, hidx_eq]

private theorem lmtTM_pre_eq_enterChild (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    (r : LmtStep (k + 1) State) (f : Option Bool) (inp : Option Bool)
    (w : Fin ((k + 1) + (k + 1)) → Option Bool) :
    lmtTargetPre M emptyAns (lmtTr M emptyAns (.enterChild r f) inp w).state
      (lmtTr M emptyAns (.enterChild r f) inp w).output inp
      (fun i => ((lmtTr M emptyAns (.enterChild r f) inp w).workTapes i).1.getD (w i)) =
      (.enterChild r f, w) := by
  dsimp only [lmtTr]
  by_cases hmat : inp = r.input ∧ ∀ i : Fin (k + 1), wData w i = lmtPostWork M r i
  · rw [ite_eq_left hmat]
    obtain ⟨hinp, hpw⟩ := hmat
    have hadd : Fin.addCases (lmtPostWork M r) (wMark w) = w := funext fun j => by
      rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact (Fin.addCases_left m).trans (hpw m).symm
      · exact Fin.addCases_right m
    rcases r with ⟨rq, rinp, rwM, hok⟩
    dsimp only at hinp hadd hpw ⊢
    subst hinp
    have h1 : wData (fun j => (pairWorkAction (fun i => (some (rwM i), (0 : SignType)))
        (fun _ => (none, (0 : SignType))) j).1.getD (w j)) = rwM :=
      funext fun i => by simp [wData, pairWorkAction_castAdd]
    have h2 : wMark (fun j => (pairWorkAction (fun i => (some (rwM i), (0 : SignType)))
        (fun _ => (none, (0 : SignType))) j).1.getD (w j)) = wMark w :=
      funext fun i => by simp [wMark, pairWorkAction_addNat]
    cases rq with
    | init =>
      dsimp only [dataWriteAct, lmtTargetPre]
      rw [dite_eq_left hok, h1, h2]
      exact Prod.ext rfl hadd
    | run _ _ _ | checkBd _ _ _ | halt _ _ =>
      dsimp only [dataWriteAct, lmtTargetPre]
      rw [dite_eq_right (fun h => nomatch h), dite_eq_left rfl, dite_eq_left hok, h1, h2]
      exact Prod.ext rfl hadd
  · rw [ite_eq_right hmat]
    simp only [noopAct, Option.getD_none, lmtTargetPre, hmat, ↓reduceIte]

private theorem lmtTM_pre_eq (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    (q : LmtState (k + 1) State M) (inp : Option Bool)
    (w : Fin ((k + 1) + (k + 1)) → Option Bool) :
    lmtTargetPre M emptyAns ((lmtTM M emptyAns).tr q inp w).state
      ((lmtTM M emptyAns).tr q inp w).output inp
      (fun i => (((lmtTM M emptyAns).tr q inp w).workTapes i).1.getD (w i)) = (q, w) := by
  simp only [lmtTM_tr]
  have hpair_none : ∀ (dS mS : Fin (k + 1) → SignType),
      (fun j => (pairWorkAction (fun i => (none, dS i))
        (fun i => (none, mS i)) j).1.getD (w j)) = w := fun _ _ => funext fun j => by
    rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
      simp [pairWorkAction_castAdd, pairWorkAction_addNat]
  cases q with
  -- Boot, halt, peek, and fence-extension states.
  | boot => cases inp <;> simp [lmtTr, noopAct, lmtTargetPre]
  | bootMark =>
    dsimp only [lmtTr, lmtTargetPre]
    refine Prod.ext rfl (funext fun j => ?_)
    rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp [allMarkWriteAct, pairWorkAction_castAdd, wData]
    · simp [allMarkWriteAct, pairWorkAction_addNat, fin_addCases_addNat, wMark]
  | tourDone ans =>
    cases inp with
    | none =>
      dsimp only [lmtTr]
      split_ifs <;> simp [noopAct, lmtTargetPre, *]
    | some _ => simp [lmtTr, noopAct, lmtTargetPre]
  | haltFinal _ => simp [lmtTr, lmtTargetPre]
  | peekStartR _ | peekBackL | extStepR _ | extStepL _ | scanMove _
  | chk1StepL _ | inv1StepL _ | chk1BackUp _ | chk1BackTrue _ | moveFwd _ _ | moveBack _ _ =>
    dsimp only [lmtTr, singleMoveAct, lockstepMoveAct]
    rw [hpair_none]
    simp [lmtTargetPre]
  | peekTest b =>
    dsimp only [lmtTr]
    cases b <;> cases he : decide (wMark w 0 = some false) <;> simp [noopAct, lmtTargetPre, he]
  | extMarkR i | extMarkL i =>
    dsimp only [lmtTr, lmtTargetPre]
    refine Prod.ext rfl (funext fun j => ?_)
    rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp [markWriteAct, pairWorkAction_castAdd, wData]
    · by_cases hm : m = i <;>
        simp [markWriteAct, pairWorkAction_addNat, fin_addCases_addNat, wMark, hm]
  -- Scan loops, `checkBlank`, and `checkInit` gates.
  | scanEnter id =>
    dsimp only [lmtTr]
    cases hk : scanKeep id (wMark w (scanTape id)) (wData w (scanTape id)) with
    | true =>
      simp only [↓reduceIte, noopAct, Option.getD_none]
      exact lmtTargetPre_scanExit M emptyAns inp w id false hk
    | false => simp [noopAct, lmtTargetPre, hk]
  | scanTest id =>
    dsimp only [lmtTr]
    cases hk : scanKeep id (wMark w (scanTape id)) (wData w (scanTape id)) with
    | true => simp [noopAct, lmtTargetPre, hk]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, noopAct, Option.getD_none]
      exact lmtTargetPre_scanExit M emptyAns inp w id true hk
  | cbSplitIn i _ | invMergeT i _ | invMergeF i _ =>
    dsimp only [lmtTr]
    cases hm : (wMark w i).isNone <;> simp [noopAct, lmtTargetPre, hm]
  | chk0 _ | inv0 _ =>
    dsimp only [lmtTr]
    cases ho : atOriginBool w <;> simp [noopAct, lmtTargetPre, ho]
  | chk1Test _ | inv1Test _ =>
    dsimp only [lmtTr]
    cases hi : inp.isNone <;> simp [noopAct, lmtTargetPre, hi]
  | atCInit f => cases f <;> simp [lmtTr, noopAct, lmtTargetPre]
  -- Core Euler tour states.
  | atChild q idx f => exact lmtTM_pre_eq_atChild M emptyAns q idx f inp w
  | fromUp r _ | fromProbe r _ =>
    dsimp only [lmtTr]
    cases hm : probeMatchBool M r inp w <;> simp [noopAct, lmtTargetPre, hm]
  | afterMoveFwd r f =>
    dsimp only [lmtTr]
    have hne_init : lmtStepNext M r ≠ .init := paddedBoundaryNext_ne_init M _ _ _
    cases hf : inFenceBool w with
    | true =>
      simp only [↓reduceIte, noopAct, Option.getD_none, lmtTargetPre]
      rw [dite_eq_right hne_init, dite_eq_right (Nat.succ_ne_zero _)]
      simp only [hf, ↓reduceIte, Nat.add_sub_cancel, Prod.mk.injEq, and_true]
      exact congrArg (fun x => LmtState.afterMoveFwd x f) (getElem_stepIdx M r)
    | false => simp [noopAct, lmtTargetPre, hf]
  | enterChild r f => exact lmtTM_pre_eq_enterChild M emptyAns r f inp w

end LocalInverse

/-! ### Unconditional non-clamping and global reversibility -/

section GlobalReversibility

variable {k : ℕ} {State : Type} [Fintype State]

/-- Boundary-safety invariant on configurations of `lmtTM` for non-empty inputs
(`1 ≤ input.length`), preserved inductively by every step and implying `NoInputClamp`. -/
private def LmtInv (M : MultiTapeTM (k + 1) Bool State) {input : List Bool}
    (c : Cfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input) : Prop :=
  match c.state with
  | none => True
  | some (.atChild q _ _) => BdWeakQ q c.inputPos
  | some (.fromUp r _) | some (.enterChild r _) => BdWeakQ r.state c.inputPos
  | some (.afterMoveFwd r _) | some (.moveBack r _) => BdWeakQ (lmtStepNext M r) c.inputPos
  | some (.moveFwd r _) | some (.fromProbe r _) =>
    ((c.inputPos.val = 0 → (r.action M).inputTape ≠ .neg) ∧
      (c.inputPos.val = input.length + 1 → (r.action M).inputTape ≠ .pos)) ∧
      BdWeakQ (lmtStepNext M r) (moveInputPos c.inputPos (r.action M).inputTape)
  | some (.chk1Test _) | some (.inv1Test _) | some (.chk1BackTrue _) | some (.chk1BackUp _) =>
    c.inputPos.val ≤ input.length - 1
  | some _ => 1 ≤ c.inputPos.val ∧ c.inputPos.val ≤ input.length

private theorem lmtInv_noInputClamp (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    {input : List Bool}
    {c : Cfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input}
    (hinv : LmtInv M c) : (lmtTM M emptyAns).NoInputClamp c := by
  cases hst : c.state with
  | none => simp only [NoInputClamp, hst]
  | some q =>
    simp only [NoInputClamp, hst, lmtTM_tr]
    simp only [LmtInv, hst] at hinv
    have h0 : (c.inputPos.val = 0 → (0 : SignType) ≠ .neg) ∧
        (c.inputPos.val = input.length + 1 → (0 : SignType) ≠ .pos) :=
      ⟨fun _ => by decide, fun _ => by decide⟩
    cases q with
    | boot => cases c.inputSymbol <;> exact h0
    | tourDone _ =>
      cases c.inputSymbol with
      | none =>
        dsimp only [lmtTr]
        split_ifs <;> exact h0
      | some _ => exact h0
    | bootMark | haltFinal _ | peekStartR _ | peekBackL | extMarkR _ | extStepR _
    | extMarkL _ | extStepL _ | scanMove _ => exact h0
    | peekTest _ | scanEnter _ | scanTest _ | cbSplitIn _ _ | invMergeT _ _ | invMergeF _ _
    | chk0 _ | inv0 _ | chk1Test _ | inv1Test _ | fromUp _ _ | afterMoveFwd _ _ | fromProbe _ _
    | enterChild _ _ =>
      dsimp only [lmtTr]
      split_ifs <;> exact h0
    | atCInit f => cases f <;> exact h0
    | atChild q' _ _ =>
      dsimp only [lmtTr]
      split_ifs <;> first | exact h0 | cases q' <;> exact h0
    | chk1StepL _ | inv1StepL _ =>
      dsimp only [lmtTr, lockstepMoveAct]
      exact ⟨fun hp => by omega, fun _ => by decide⟩
    | chk1BackTrue _ | chk1BackUp _ =>
      dsimp only [lmtTr, lockstepMoveAct]
      exact ⟨fun _ => by decide, fun hp => by omega⟩
    | moveFwd _ _ => exact hinv.1
    | moveBack r _ => exact (bdWeakQ_backward M r hinv).neg_noClamp

private theorem lmtInv_step_scanExit (M : MultiTapeTM (k + 1) Bool State) {input : List Bool}
    {c : Cfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input}
    (hlo : 1 ≤ c.inputPos.val) (hhi : c.inputPos.val ≤ input.length) (id' : ScanId (k + 1)) :
    LmtInv M ((noopAct (K := k + 1) (some (scanExit M id'))).apply c) := by
  cases id' with
  | extRetR _ | cbRetTrue _ _ | invGoR _ _ =>
    dsimp only [scanExit]
    split_ifs <;> simp [LmtInv, noopAct, Action.apply_state, Action.apply_inputPos, hlo, hhi]
  | extGoR _ | extRetL _ | extGoL _ | cbGoL _ _ | cbScanR _ _ | cbRetFalseL _ _
  | cbRetFalseR _ _ | invRetTrue _ _ | invRetFalseR _ _ | invRetFalseL _ _ | invScanL _ _ =>
    simp [scanExit, LmtInv, noopAct, Action.apply_state, Action.apply_inputPos, hlo, hhi]

private theorem lmtInv_step_fromUp (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    {input : List Bool} (hne : 1 ≤ input.length)
    {c : Cfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input}
    {r : LmtStep (k + 1) State} {f : Option Bool} (hinv : BdWeakQ r.state c.inputPos) :
    LmtInv M ((lmtTr M emptyAns (.fromUp r f) c.inputSymbol c.workTapeSymbols).apply c) := by
  dsimp only [lmtTr]
  split_ifs with hm
  · simp only [LmtInv, noopAct, Action.apply_state, Action.apply_inputPos, moveInputPos_zero]
    have hinp : inputAt input c.inputPos.val = r.input := by
      simp only [probeMatchBool, Bool.and_eq_true, decide_eq_true_eq,
        Cfg.inputSymbol_eq_inputAt] at hm
      exact hm.2.1
    have hok := r.inpOk
    dsimp only [lmtStepNext, LmtStep.action]
    rw [← hinp] at hok ⊢
    exact bdWeakQ_forward M hne (w := r.work) hinv hok
  · simpa only [LmtInv, noopAct, Action.apply_state, Action.apply_inputPos, moveInputPos_zero]
      using hinv

private theorem lmtInv_step_fromProbe (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    {input : List Bool}
    {c : Cfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input}
    {r : LmtStep (k + 1) State} {f : Option Bool}
    (hnc : (c.inputPos.val = 0 → (r.action M).inputTape ≠ .neg) ∧
      (c.inputPos.val = input.length + 1 → (r.action M).inputTape ≠ .pos))
    (hnext : BdWeakQ (lmtStepNext M r) (moveInputPos c.inputPos (r.action M).inputTape)) :
    LmtInv M ((lmtTr M emptyAns (.fromProbe r f) c.inputSymbol c.workTapeSymbols).apply c) := by
  dsimp only [lmtTr]
  split_ifs with hm
  · simp only [LmtInv, noopAct, Action.apply_state, Action.apply_inputPos, moveInputPos_zero]
    have hinp : inputAt input c.inputPos.val = r.input := by
      simp only [probeMatchBool, Bool.and_eq_true, decide_eq_true_eq,
        Cfg.inputSymbol_eq_inputAt] at hm
      exact hm.2.1
    exact (moveInputPos_neg_moveInputPos hnc ▸ (bdWeakQ_backward M r hnext).bdWeakQ_pre) hinp
  · simpa only [LmtInv, noopAct, Action.apply_state, Action.apply_inputPos, moveInputPos_zero]
      using And.intro hnc hnext

private theorem lmtInv_step (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    {input : List Bool} (hne : 1 ≤ input.length)
    {c : Cfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input}
    (hinv : LmtInv M c) : LmtInv M ((lmtTM M emptyAns).step c) := by
  cases hst : c.state with
  | none =>
    rw [step_of_halt hst]
    exact hinv
  | some q =>
    rw [step_of_state hst, lmtTM_tr]
    simp only [LmtInv, hst] at hinv
    cases q with
    -- Boot, halt, peek, fence-extension, and blank-check states preserve `1 ≤ inPos ≤ n`.
    | boot =>
      cases c.inputSymbol <;>
        simp [lmtTr, LmtInv, noopAct, Action.apply_state, Action.apply_inputPos, hinv]
    | tourDone _ =>
      cases c.inputSymbol with
      | none =>
        dsimp only [lmtTr]
        split_ifs <;> simp [LmtInv, noopAct, Action.apply_state, Action.apply_inputPos, hinv]
      | some _ => simp [lmtTr, LmtInv, noopAct, Action.apply_state, Action.apply_inputPos, hinv]
    | haltFinal _ => simp [lmtTr, LmtInv, Action.apply_state]
    | bootMark | peekStartR _ | peekBackL | extStepR _ | extStepL _ | scanMove _
    | extMarkR _ | extMarkL _ =>
      simp [lmtTr, LmtInv, allMarkWriteAct, singleMoveAct, markWriteAct,
        Action.apply_state, Action.apply_inputPos, hinv]
    | peekTest _ | cbSplitIn _ _ | invMergeT _ _ | invMergeF _ _ | chk1Test _ | inv1Test _
    | afterMoveFwd _ _ =>
      dsimp only [lmtTr]
      split_ifs <;> simp [LmtInv, noopAct, Action.apply_state, Action.apply_inputPos, hinv]
    | chk0 _ | inv0 _ =>
      dsimp only [lmtTr]
      split_ifs <;> simp [LmtInv, noopAct, Action.apply_state, Action.apply_inputPos, BdWeakQ, hinv]
    | scanEnter id | scanTest id =>
      dsimp only [lmtTr]
      split_ifs <;> first
        | exact lmtInv_step_scanExit M hinv.1 hinv.2 id
        | simp [LmtInv, noopAct, Action.apply_state, Action.apply_inputPos, hinv]
    -- `checkInit` / `checkInit⁻¹` input-head shift by `±1`.
    | chk1StepL _ | inv1StepL _ =>
      simp only [lmtTr, LmtInv, lockstepMoveAct, Action.apply_state, Action.apply_inputPos,
        val_moveInputPos_neg]
      omega
    | chk1BackTrue _ | chk1BackUp _ =>
      simp only [lmtTr, LmtInv, lockstepMoveAct, Action.apply_state, Action.apply_inputPos,
        val_moveInputPos_pos]
      omega
    | atCInit f =>
      cases f <;> simp [lmtTr, LmtInv, noopAct, Action.apply_state, Action.apply_inputPos, hinv]
    -- Core Euler tour states preserve `BdWeakQ` across forward and backward transitions.
    | atChild q' _ _ =>
      dsimp only [lmtTr]
      split_ifs with hlt
      · simp only [LmtInv, noopAct, Action.apply_state, Action.apply_inputPos, moveInputPos_zero]
        rwa [(mem_inSteps M q' _).mp (List.getElem_mem hlt)]
      · simpa [LmtInv, noopAct, Action.apply_state, Action.apply_inputPos] using hinv
      · simpa [LmtInv, dataWriteAct, Action.apply_state, Action.apply_inputPos] using hinv
      · cases q' <;>
          simpa [LmtInv, BdWeakQ, noopAct, Action.apply_state, Action.apply_inputPos] using hinv
    | fromUp _ _ => exact lmtInv_step_fromUp M emptyAns hne hinv
    | moveFwd _ _ =>
      simp only [LmtInv, Action.apply_state, Action.apply_inputPos]
      exact hinv.2
    | moveBack r _ =>
      have hbw := bdWeakQ_backward M r hinv
      exact ⟨hbw.fwd_noClamp, by
        simpa [lmtTr, lockstepMoveAct, Action.apply_inputPos, hbw.move_cancel] using hinv⟩
    | fromProbe _ _ => exact lmtInv_step_fromProbe M emptyAns hinv.1 hinv.2
    | enterChild r _ =>
      dsimp only [lmtTr]
      split_ifs
      · cases hr : r.state <;>
          simpa [LmtInv, dataWriteAct, Action.apply_state, Action.apply_inputPos,
            hr, BdWeakQ] using hinv
      · simpa [LmtInv, noopAct, Action.apply_state, Action.apply_inputPos] using hinv

/-- On the empty input `[]`, `lmtTM M emptyAns` transitions through `.haltFinal emptyAns` at step 1
and halts with output `[emptyAns]` at step 2 without moving any work-tape head. -/
theorem lmtTM_runFrom_nil (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) :
    (lmtTM M emptyAns).runFrom ((lmtTM M emptyAns).initCfg []) 1 =
      Cfg.mk (some (.haltFinal emptyAns)) ⟨1, by decide⟩ (fun _ _ => none) (fun _ => 0) [] ∧
    (lmtTM M emptyAns).runFrom ((lmtTM M emptyAns).initCfg []) 2 =
      Cfg.mk none ⟨1, by decide⟩ (fun _ _ => none) (fun _ => 0) [emptyAns] := by
  let L := lmtTM M emptyAns
  have h1 : L.runFrom (L.initCfg []) 1 =
      Cfg.mk (some (.haltFinal emptyAns)) ⟨1, by decide⟩ (fun _ _ => none) (fun _ => 0) [] := by
    rw [runFrom, Function.iterate_one, step_of_state (q := .boot) rfl, lmtTM_tr,
      inputSymbol_eq_none_of_boundary (Or.inr rfl)]
    apply Cfg.ext <;> rfl
  refine ⟨h1, ?_⟩
  rw [runFrom_succ, h1, step_of_state (q := .haltFinal emptyAns) rfl, lmtTM_tr]
  apply Cfg.ext <;> rfl

private theorem lmtTM_noInputClamp (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    (input : List Bool) (t : ℕ) :
    (lmtTM M emptyAns).NoInputClamp
      ((lmtTM M emptyAns).runFrom ((lmtTM M emptyAns).initCfg input) t) := by
  let L := lmtTM M emptyAns
  rcases Nat.eq_zero_or_pos input.length with hlen0 | hne
  · obtain rfl : input = [] := List.eq_nil_of_length_eq_zero hlen0
    obtain ⟨h1, h2⟩ := lmtTM_runFrom_nil M emptyAns
    rcases t with _ | _ | m
    · simp only [runFrom, Function.iterate_zero_apply, NoInputClamp, lmtTM_tr]
      change (1 = 0 → (lmtTr M emptyAns .boot (L.initCfg []).inputSymbol _).inputTape ≠ .neg) ∧
        (1 = 1 → (lmtTr M emptyAns .boot (L.initCfg []).inputSymbol _).inputTape ≠ .pos)
      cases (L.initCfg []).inputSymbol <;>
        exact ⟨by simp [lmtTr, noopAct], by simp [lmtTr, noopAct]⟩
    · rw [h1]
      simp only [NoInputClamp, lmtTM_tr, lmtTr]
      exact ⟨fun _ => by decide, fun _ => by decide⟩
    · rw [runFrom_eq_of_halt L _ (by omega : 2 ≤ m + 2) (congrArg Cfg.state h2), h2]
      trivial
  · have hinv : ∀ m, LmtInv M (L.runFrom (L.initCfg input) m) := by
      intro m
      induction m with
      | zero => exact ⟨le_rfl, hne⟩
      | succ m ih =>
        rw [runFrom_succ]
        exact lmtInv_step M emptyAns hne ih
    exact lmtInv_noInputClamp M emptyAns (hinv t)

private theorem lmtTM_halt_iff (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    (q : LmtState (k + 1) State M) (inp : Option Bool)
    (w : Fin ((k + 1) + (k + 1)) → Option Bool) :
    (((lmtTM M emptyAns).tr q inp w).state = none ↔ ∃ ans, q = .haltFinal ans) ∧
    (((lmtTM M emptyAns).tr q inp w).output.isSome = true ↔ ∃ ans, q = .haltFinal ans) := by
  rw [lmtTM_tr]
  cases q with
  | haltFinal _ => simp [lmtTr]
  | boot => cases inp <;> simp [lmtTr, noopAct]
  | tourDone _ =>
    cases inp with
    | none =>
      dsimp only [lmtTr]
      split_ifs <;> simp [noopAct]
    | some _ => simp [lmtTr, noopAct]
  | bootMark | peekStartR _ | peekBackL | extMarkR _ | extStepR _ | extMarkL _ | extStepL _
  | scanMove _ | chk1StepL _ | inv1StepL _ | chk1BackTrue _ | chk1BackUp _
  | moveFwd _ _ | moveBack _ _ =>
    simp [lmtTr, allMarkWriteAct, singleMoveAct, markWriteAct, lockstepMoveAct]
  | peekTest _ | scanEnter _ | scanTest _ | cbSplitIn _ _ | invMergeT _ _ | invMergeF _ _
  | chk0 _ | inv0 _ | chk1Test _ | inv1Test _ | fromUp _ _ | afterMoveFwd _ _
  | fromProbe _ _ | enterChild _ _ =>
    dsimp only [lmtTr]
    split_ifs <;> simp [noopAct, dataWriteAct]
  | atCInit f => cases f <;> simp [lmtTr, noopAct]
  | atChild q' _ _ =>
    dsimp only [lmtTr]
    split_ifs
    · simp [noopAct]
    · simp [noopAct]
    · simp [dataWriteAct]
    · cases q' <;> simp [noopAct]

/-- Every running transition of `lmtTM M emptyAns` emits no output symbol. -/
theorem lmtTM_output_none_of_isSome (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    (q : LmtState (k + 1) State M) (inp : Option Bool)
    (w : Fin ((k + 1) + (k + 1)) → Option Bool)
    (hrun : ((lmtTM M emptyAns).tr q inp w).state.isSome = true) :
    ((lmtTM M emptyAns).tr q inp w).output = none := by
  have ⟨hstate, hout⟩ := lmtTM_halt_iff M emptyAns q inp w
  cases h : ((lmtTM M emptyAns).tr q inp w).output with
  | none => rfl
  | some _ =>
    rw [hstate.mpr (hout.mp (h.symm ▸ rfl))] at hrun
    exact Bool.noConfusion hrun

/-- `lmtTM M emptyAns` is unconditionally globally reversible for every `(k + 1)`-tape binary
`MultiTapeTM` `M` and empty-input answer `emptyAns` [LangeMcKenzieTapp2000]. -/
theorem lmtTM_isReversible (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) :
    (lmtTM M emptyAns).IsReversible :=
  IsReversible.of_local_witness (lmtTM_noInputClamp M emptyAns)
    (fun q₁ q₂ inp₁ inp₂ w₁ w₂ hst => by
      rw [Bool.eq_iff_iff, (lmtTM_halt_iff M emptyAns q₁ inp₁ w₁).2,
        (lmtTM_halt_iff M emptyAns q₂ inp₂ w₂).2, ← (lmtTM_halt_iff M emptyAns q₁ inp₁ w₁).1,
        ← (lmtTM_halt_iff M emptyAns q₂ inp₂ w₂).1, hst])
    (lmtTargetMoves M) (lmtTM_moves_eq M emptyAns)
    (lmtTargetPre M emptyAns) (lmtTM_pre_eq M emptyAns)

end GlobalReversibility

end Cslib.Complexity.LangeMcKenzieTapp
