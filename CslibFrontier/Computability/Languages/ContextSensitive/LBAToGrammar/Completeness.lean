/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextSensitive.LBAToGrammar.Grammar
import CslibFrontier.Computability.Languages.ContextSensitive.LBAToGrammar.Sweep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Space
import Mathlib.Tactic.FinCases

/-!
# Completeness of the LBA-to-grammar translation

Internal completeness module under `Cslib.LBAToGrammar.Internal` proving that every word accepted
by `M` is derived by `lbaGrammar M` (`lbaGrammar_complete`). Each machine step along a running
accepting path is simulated by a right sweep, turnaround, and left sweep within the folded
`blockSize M * w.length` space budget, followed by a terminal cleanup sweep.

## Main results

* `Cslib.LBAToGrammar.Internal.lbaGrammar_complete`: every word accepted by `M` lies in
  `(lbaGrammar M).language`.
-/

public section

namespace Cslib.LBAToGrammar.Internal

open _root_.Turing PostCorrespondence Relation _root_.Cslib.Language
  _root_.Cslib.Language.PhraseStructureGrammar

variable {T : Type}

/-! ### Initialization, right/left sweeps, single-step simulation, and cleanup -/

section Derivation

variable {M : LinearBoundedAutomaton T} {w : List T}

private theorem derives_initCells (hw : 1 ≤ w.length) :
    (lbaGrammar M).Derives [.nonterminal .start]
      (cellsWithToken (initCells M w) 0 (.idle M.ntm.q₀ .empty)) := by
  cases w with
  | nil => simp at hw
  | cons a rest =>
    cases rest with
    | nil =>
      refine ReflTransGen.single ⟨[], _, [], mem_lbaGrammar_rules.mpr (.genSingle a), rfl, ?_⟩
      simp [initCells, cellsWithToken]
    | cons b bs =>
      let mid := (b :: bs).dropLast
      let last := (b :: bs).getLast (List.cons_ne_nil _ _)
      rw [← List.dropLast_append_getLast (List.cons_ne_nil b bs)]
      let genTail (ms : List T) : List (Symbol T (LbaNT T M)) :=
        ms.map (fun c => .nonterminal (.cell none (blankCell M c .mid))) ++
          [.nonterminal (.cell none (blankCell M last .right))]
      have hMidLoop : ∀ ms : List T,
          (lbaGrammar M).Derives (.nonterminal .gen :: genTail [])
            (.nonterminal .gen :: genTail ms) := fun ms => by
        induction ms with
        | nil => exact ReflTransGen.refl
        | cons c ms ih =>
          exact ih.tail ⟨[], _, genTail ms, mem_lbaGrammar_rules.mpr (.genMid c), rfl, rfl⟩
      exact (ReflTransGen.head
          ⟨[], _, [], mem_lbaGrammar_rules.mpr (.genRight last), rfl, rfl⟩
          (hMidLoop mid)).tail
        ⟨[], _, genTail mid, mem_lbaGrammar_rules.mpr (.genLeft a), rfl,
          cellsWithToken_initCells_cons_append a mid last⟩

private theorem derives_rightSweep {cells : List (CellData M)}
    {c : Cfg 1 M.Symbol M.State (M.framedInput w)} {spec : StepSpec M}
    (hinSym : spec.inSym = c.inputSymbol) (hworkSym : spec.workSym = c.workTapeSymbols 0)
    (hrep : TapeRep M cells c) :
    ∀ m : ℕ, (hm : m < cells.length) →
      ∃ (cellsR : List (CellData M)) (si sw : Bool) (carry : Carry),
        cellsR.length = cells.length ∧ RightInv M cellsR c spec m si sw (some carry) ∧
        (lbaGrammar M).Derives
          (cellsWithToken cells 0 (.scanRight spec false false none))
          (cellsWithToken cellsR m (.scanRight spec si sw (some carry))) := by
  intro m
  induction m with
  | zero =>
    intro h0
    obtain ⟨res, hupd, hr'⟩ := (RightInv.ofTapeRep hrep spec).scanRight_exists h0 hinSym hworkSym
    exact ⟨cells.set 0 res.cell, res.seenIn, res.seenWork, res.carry, List.length_set, hr',
      ReflTransGen.single (produces_cell_same cells h0 _ _ res.cell
        (.rightLocal spec false false cells[0] res hupd))⟩
  | succ m ih =>
    intro hm1
    obtain ⟨cellsR, si, sw, carry, hlenR, hrR, hderR⟩ := ih (by omega)
    have hm1' : m + 1 < cellsR.length := by omega
    obtain ⟨d₂', hDep, hrM⟩ := hrR.depositRight_exists hm1'
    have hNotR := (hrR.posValid.isRight_eq_false_iff (by omega)).mpr hm1'
    have hStepMove := produces_cell_right cellsR hm1' _ _ d₂'
      (.rightMove spec si sw carry cellsR[m] cellsR[m + 1] d₂' hNotR hDep)
    obtain ⟨res, hupd, hr'⟩ :=
      hrM.scanRight_exists (List.length_set.symm ▸ hm1') hinSym hworkSym
    have hStepLoc := produces_cell_same (cellsR.set (m + 1) d₂') (List.length_set.symm ▸ hm1')
      _ _ res.cell (.rightLocal spec si sw _ res hupd)
    exact ⟨(cellsR.set (m + 1) d₂').set (m + 1) res.cell, res.seenIn, res.seenWork, res.carry,
      by simp [hlenR], hr', (hderR.tail hStepMove).tail hStepLoc⟩

private theorem derives_leftSweep {cellsR : List (CellData M)}
    {c' : Cfg 1 M.Symbol M.State (M.framedInput w)}
    (hl0 : LeftInv M cellsR c' (cellsR.length - 1) none) :
    ∀ k : ℕ, (hk : k < cellsR.length) →
      ∃ (cellsL : List (CellData M)) (carry : Carry),
        cellsL.length = cellsR.length ∧
        LeftInv M cellsL c' (cellsR.length - 1 - k) (some carry) ∧
        (lbaGrammar M).Derives
          (cellsWithToken cellsR (cellsR.length - 1)
            (.scanLeft c'.state (outSummaryOf M c'.output) none))
          (cellsWithToken cellsL (cellsR.length - 1 - k)
            (.scanLeft c'.state (outSummaryOf M c'.output) (some carry))) := by
  intro k
  induction k with
  | zero =>
    intro hk
    set idx := cellsR.length - 1
    have hidx : idx < cellsR.length := by omega
    let res := scanLeftLocal M cellsR[idx]
    exact ⟨cellsR.set idx res.cell, res.carry, List.length_set, hl0.local hidx,
      ReflTransGen.single (produces_cell_same cellsR hidx _ _ res.cell
        (.leftLocal c'.state (outSummaryOf M c'.output) cellsR[idx]))⟩
  | succ k ih =>
    intro hk
    obtain ⟨cellsL, carry, hlenL, hlL, hderL⟩ := ih (by omega)
    set m := cellsR.length - 1 - k
    have hm0 : 0 < m := by omega
    have hmLt : m < cellsL.length := by omega
    have hmSub : m - 1 = cellsR.length - 1 - (k + 1) := by omega
    obtain ⟨d₁', hDep, hlM⟩ := hlL.depositLeft_exists hm0 hmLt
    have hNotL := (hlL.posValid.isLeft_eq_false_iff hmLt).mpr hm0
    have hStepMove := produces_cell_left cellsL hm0 hmLt _ _ d₁'
      (.leftMove c'.state (outSummaryOf M c'.output) carry cellsL[m - 1] d₁' cellsL[m] hNotL hDep)
    let cellsM := cellsL.set (m - 1) d₁'
    have hm1Lt : m - 1 < cellsM.length := List.length_set.symm ▸ Nat.sub_lt_of_lt hmLt
    let res := scanLeftLocal M cellsM[m - 1]
    have hStepLoc := produces_cell_same cellsM hm1Lt _ _ res.cell
      (.leftLocal c'.state (outSummaryOf M c'.output) cellsM[m - 1])
    rw [← hmSub]
    exact ⟨cellsM.set (m - 1) res.cell, res.carry, by simp [cellsM, hlenL],
      hlM.local hm1Lt, (hderL.tail hStepMove).tail hStepLoc⟩

private theorem derives_simulate_step {cells : List (CellData M)}
    {c : Cfg 1 M.Symbol M.State (M.framedInput w)} {q : M.State} {act : Action 1 M.Symbol M.State}
    (htr : M.ntm.Tr q c.inputSymbol c.workTapeSymbols act) (hrep : TapeRep M cells c)
    (hbound : ((act.apply c).workTapePos 0).natAbs < blockSize M * cells.length) :
    ∃ cells' : List (CellData M),
      TapeRep M cells' (act.apply c) ∧
      (lbaGrammar M).Derives
        (cellsWithToken cells 0 (.idle q (outSummaryOf M c.output)))
        (cellsWithToken cells' 0
          (match act.state with
           | some q' => .idle q' (outSummaryOf M (act.apply c).output)
           | none =>
             if outSummaryOf M (act.apply c).output = .accept then .cleanup
             else .scanLeft none (outSummaryOf M (act.apply c).output) (some Carry.empty))) := by
  have h0 : 0 < cells.length := hrep.nonempty
  let spec : StepSpec M := ⟨c.inputSymbol, c.workTapeSymbols 0, act, outSummaryOf M c.output⟩
  have htr' : M.ntm.Tr q spec.inSym (fun _ => spec.workSym) spec.act := by
    rwa [show (fun _ : Fin 1 => c.workTapeSymbols 0) = c.workTapeSymbols by
      funext i
      fin_cases i
      rfl]
  have hStart := produces_cell_same_self cells h0 _ _
    (.startStep q spec cells[0] htr' ((hrep.posValid.isLeft_eq_true_iff h0).mpr rfl))
  obtain ⟨cellsR, si, sw, carry, hlenR, hrR, hderR⟩ :=
    derives_rightSweep (spec := spec) rfl rfl hrep (cells.length - 1) (by omega)
  have hmEndR : cellsR.length - 1 = cells.length - 1 := by omega
  obtain ⟨rfl, rfl, rfl⟩ := (hmEndR.symm ▸ hrR).end_carries (hlenR.symm ▸ hbound)
  have hTurn : (lbaGrammar M).Produces
      (cellsWithToken cellsR (cells.length - 1) (.scanRight spec true true (some Carry.empty)))
      (cellsWithToken cellsR (cells.length - 1)
        (.scanLeft act.state (outSummaryOf M (act.apply c).output) none)) := by
    rw [Action.apply_output, outSummaryOf_append M c.output act.output]
    exact produces_cell_same_self cellsR (idx := cells.length - 1) (by omega) _ _
      (.turnLeft spec _ ((hrR.posValid.isRight_eq_true_iff (by omega)).mpr (by omega)))
  obtain ⟨cellsL, carryL, hlenL, hlL, hderL⟩ :=
    derives_leftSweep (hmEndR.symm ▸ hrR).turnLeft.2.2 (cellsR.length - 1) (by omega)
  rw [Nat.sub_self] at hlL hderL
  obtain ⟨rfl, hrepL⟩ := hlL.at_zero
  have hToLeft : (lbaGrammar M).Derives (cellsWithToken cells 0 (.idle q spec.out))
      (cellsWithToken cellsL 0
        (.scanLeft act.state (outSummaryOf M (act.apply c).output) (some Carry.empty))) :=
    ((ReflTransGen.head hStart hderR).tail hTurn).trans (hmEndR ▸ hderL)
  have hIsL : (cellsL[0]'(by omega)).pos.isLeft = true :=
    (hrepL.posValid.isLeft_eq_true_iff (by omega)).mpr rfl
  refine ⟨cellsL, hrepL, ?_⟩
  cases hst : act.state with
  | some q' =>
    rw [hst] at hToLeft
    exact hToLeft.tail (produces_cell_same_self cellsL (idx := 0) (by omega) _ _
      (.finishContinue q' (outSummaryOf M (act.apply c).output) cellsL[0] hIsL))
  | none =>
    rw [hst] at hToLeft
    split_ifs with haccOut
    · rw [haccOut] at hToLeft
      exact hToLeft.tail (produces_cell_same_self cellsL (idx := 0) (by omega) _ _
        (.finishAccept cellsL[0] hIsL))
    · exact hToLeft

private theorem derives_cleanup {cells : List (CellData M)} (hvc : ValidCells M w cells) :
    (lbaGrammar M).Derives (cellsWithToken cells 0 .cleanup) (w.map Symbol.terminal) := by
  have hLoop : ∀ m : ℕ, m ≤ cells.length →
      (lbaGrammar M).Derives (cellsWithToken cells 0 .cleanup)
        ((w.take m).map Symbol.terminal ++
          if m < cells.length then cellsWithToken (cells.drop m) 0 .cleanup else []) := by
    intro m
    induction m with
    | zero =>
      intro _
      simpa [show 0 < cells.length from hvc.nonempty] using ReflTransGen.refl
    | succ m ih =>
      intro hm
      have hmlt : m < cells.length := by omega
      have hprev := ih (by omega)
      simp only [hmlt, ↓reduceIte] at hprev
      have htake := hvc.take_add_one_map_terminal hmlt
      by_cases hlast : m + 1 < cells.length
      · have hNotR := (hvc.posValid.isRight_eq_false_iff hmlt).mpr hlast
        simp only [hlast, ↓reduceIte]
        refine hprev.tail ⟨(w.take m).map Symbol.terminal, _, cellSyms (cells.drop (m + 2)),
          mem_lbaGrammar_rules.mpr (.cleanupStep cells[m] cells[m + 1] hNotR), ?_, ?_⟩
        · rw [cellsWithToken_drop_zero cells hmlt .cleanup, List.drop_eq_getElem_cons hlast]
          simp only [cellSyms, List.map_cons, List.append_assoc, List.cons_append, List.nil_append]
        · rw [htake, cellsWithToken_drop_zero cells hlast .cleanup]
          simp [List.append_assoc]
      · have hIsR := (hvc.posValid.isRight_eq_true_iff hmlt).mpr (by omega)
        simp only [hlast, ↓reduceIte, List.append_nil]
        refine hprev.tail ⟨(w.take m).map Symbol.terminal, _, [],
          mem_lbaGrammar_rules.mpr (.cleanupEnd cells[m] hIsR), ?_, by simp [htake]⟩
        rw [cellsWithToken_drop_zero cells hmlt .cleanup, List.drop_eq_nil_of_le (by omega)]
        simp [cellSyms]
  simpa [hvc.length_eq] using hLoop cells.length le_rfl

end Derivation

/-- Every word accepted by `M` is generated by `lbaGrammar M`. -/
theorem lbaGrammar_complete (M : LinearBoundedAutomaton T) {w : List T}
    (hacc : M.Accepts w) : w ∈ (lbaGrammar M).language := by
  cases w with
  | nil =>
    exact ReflTransGen.single ⟨[], _, [], mem_lbaGrammar_rules.mpr (.eps hacc), rfl, rfl⟩
  | cons a rest =>
    set w := a :: rest
    have hw : 1 ≤ w.length := by simp [w]
    obtain ⟨q, hhead, hhalt, hout⟩ := M.accepts_iff_exists_running.mp hacc
    have hRunBound : ∀ i : Fin (q.length + 1),
        ((q i).workTapePos 0).natAbs < blockSize M * w.length := fun i => by
      let p : M.ntm.RunPath (M.framedInput w) :=
        ⟨i.val, fun j => q ⟨j.val, by omega⟩, fun j => (q.step ⟨j.val, by omega⟩).2⟩
      have hlt := MultiTapeNTM.RunPath.natAbs_lt_spaceUsedByTape p 0
        (fun pos => congrArg (fun x => x.workTapes 0 pos) hhead)
        (congrArg (fun x => x.workTapePos 0) hhead)
      exact (hlt.1.trans_le ((by simp [MultiTapeNTM.RunPath.space] :
          p.spaceUsedByTape 0 ≤ p.space).trans (M.runsInLinearSpace w ⟨p, hhead⟩))).trans
        (spaceBound_lt_mul_blockSize M hw)
    have hSim : ∀ i : Fin (q.length + 1),
        ∃ cells : List (CellData M),
          TapeRep M cells (q i) ∧
          (lbaGrammar M).Derives [.nonterminal .start]
            (cellsWithToken cells 0
              (match (q i).state with
               | some st => .idle st (outSummaryOf M (q i).output)
               | none =>
                 if outSummaryOf M (q i).output = .accept then .cleanup
                 else
                   .scanLeft none (outSummaryOf M (q i).output) (some Carry.empty))) := fun i => by
      induction i using Fin.induction with
      | zero =>
        have hq0 : q 0 = M.ntm.initCfg (M.framedInput w) := hhead
        refine ⟨initCells M w, hq0.symm ▸ tapeRep_initCells M hw, ?_⟩
        rw [hq0]
        exact derives_initCells hw
      | succ i ih =>
        obtain ⟨cells, hrep, hder⟩ := ih
        obtain ⟨hrunning, hstepM⟩ := q.step i
        obtain ⟨st, hst⟩ := Option.ne_none_iff_exists'.mp hrunning
        rw [hst] at hder
        obtain ⟨act, htr, hnext⟩ :
            ∃ act, M.ntm.Tr st (q i.castSucc).inputSymbol (q i.castSucc).workTapeSymbols act ∧
              q i.succ = act.apply (q i.castSucc) := by
          simpa [MultiTapeNTM.Step, hst] using hstepM
        have hbd :
            ((act.apply (q i.castSucc)).workTapePos 0).natAbs < blockSize M * cells.length :=
          hrep.length_eq ▸ hnext.symm ▸ hRunBound i.succ
        obtain ⟨cells', hrep', hstepDer⟩ := derives_simulate_step htr hrep hbd
        exact ⟨cells', hnext.symm ▸ hrep', hder.trans (hnext.symm ▸ hstepDer)⟩
    obtain ⟨cellsF, hrepF, hderF⟩ := hSim (Fin.last q.length)
    have hstF : (q (Fin.last q.length)).state = none := hhalt
    have houtF : (q (Fin.last q.length)).output = [M.acceptSymbol] := hout
    rw [hstF, houtF,
      ite_eq_left_iff.mpr fun h => absurd ((outSummaryOf_eq_accept_iff M _).mpr rfl) h] at hderF
    exact hderF.trans (derives_cleanup hrepF.toValidCells)

end Cslib.LBAToGrammar.Internal
