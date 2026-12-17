/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.Classes.AWPP
import CslibFrontier.Computability.Complexity.Classes.AWPP.WPP
import CslibFrontier.Computability.Complexity.Classes.BPPpath
import CslibFrontier.Computability.Complexity.Classes.BPPpath.ApproximateCounting
import CslibFrontier.Computability.Complexity.Classes.Oracle.ArthurMerlin
import CslibFrontier.Computability.Complexity.Classes.SBP
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-! Concrete approximate-counting and `BPPpath` witnesses, including boundary and padding cases. -/

namespace CslibFrontierTests.ApproximateCounting

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-- Ratios 3/4 and 1/4 exercise both approximate cases, not only exact characteristic gaps. -/
example : {w : List Bool | w.headD false = true} ∈ AWPP encBits := by
  have hf : ComputableInPolyTime
      (fun w : List Bool => if w.headD false then (3 : ℤ) else 1) encBits encIntBin := by
    fun_prop
  refine ⟨_, mem_GapP_of_polyTime hf, 2, fun w => ?_⟩
  simp only [Set.mem_ofPred_eq]
  cases w.headD false <;> norm_num

/-- A length-dependent, exponentially large numerator and denominator. -/
example : {w : List Bool | w.headD false = true} ∈ AWPP encBits := by
  have hf : ComputableInPolyTime
      (fun w : List Bool => if w.headD false then (2 : ℤ) ^ w.length else 0)
      encBits encIntBin := by fun_prop
  refine ⟨_, mem_GapP_of_polyTime hf, Polynomial.X, fun w => ?_⟩
  have hp : 0 ≤ (2 : ℤ) ^ w.length := by positivity
  cases h : w.headD false <;> simp only [encBits_apply, Polynomial.eval_X, h,
    Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq]
  all_goals constructor <;> simp_all

/-- Zero thresholds are allowed on members, even with a zero accepting count. -/
example : (Set.univ : Set (List Bool)) ∈ SBP encBits :=
  ⟨0, SharpP.zero_mem, fun _ => 0, .const 0, fun _ => by simp⟩

/-- A nonmember may have a positive count: one is strictly less than 3/2. -/
example : (∅ : Set (List Bool)) ∈ SBP encBits :=
  ⟨1, SharpP.one_mem, fun _ => 3, .const 3, fun _ => by simp⟩

/-- A negative, non-dyadic target tests the WPP normalization away from powers of two. -/
example : {w : List Bool | w.headD false = true} ∈ WPP encBits := by
  let f (w : List Bool) : ℤ := -(3 * 2 ^ w.length)
  have hf : ComputableInPolyTime f encBits encIntBin := by dsimp [f]; fun_prop
  have hg : ComputableInPolyTime
      (fun w : List Bool => if w.headD false then f w else 0) encBits encIntBin := by fun_prop
  have hn (w : List Bool) : f w ≠ 0 := by simp [f]
  refine ⟨_, mem_GapP_of_polyTime hg, f, hf, hn, fun w => ?_, fun w => ?_⟩
  · cases w.headD false <;> simp
  · simp only [Set.mem_ofPred_eq]
    cases w.headD false <;> simp [(hn w).symm]

section BPPpath

/-- The empty language: one rejecting path and no accepting path on every input. -/
example {α : Type} {enc : α ↪ List Bool} : (∅ : Set α) ∈ BPPpath enc :=
  ⟨0, SharpP.zero_mem, 1, SharpP.one_mem, fun _ => by simp⟩

/-- A language decided by a polynomial-time predicate `p`: a single path, accepting exactly when
`p` holds. The ratio conditions hold with one path against none. -/
example {α : Type} {enc : α ↪ List Bool} (p : α → Bool)
    (hp : ComputableInPolyTime p enc encBool) :
    {a | p a = true} ∈ BPPpath enc := by
  refine ⟨fun a => if p a then 1 else 0, SharpP.ite_mem hp SharpP.one_mem SharpP.zero_mem,
    fun a => if p a then 0 else 1, SharpP.ite_mem hp SharpP.zero_mem SharpP.one_mem,
    fun a => ?_⟩
  cases h : p a <;> simp [h]

/-- Composing `BPOp_PWithOracle` with Zachos's oracle lowness (`BPPWithOracle_eq_BPP`) collapses
`BP·P^A` to `BPP` for any oracle `A ∈ BPP`. -/
example {α : Type} {enc : α ↪ List Bool} {A : Set (List Bool)} (hA : A ∈ BPP encBits) :
    BPOp enc (PWithOracle A (encProd enc encBits)) = BPP enc :=
  BPOp_PWithOracle.trans (BPPWithOracle_eq_BPP hA enc)

/-- Composing `BPPpath_subset_BPPWithOracle_SAT` with Zachos's oracle lowness
(`BPPWithOracle_eq_BPP`): if `encCNF '' SAT ∈ BPP`, then `BPPpath ⊆ BPP`. -/
example {α : Type} {enc : α ↪ List Bool} (hSAT : (encCNF '' SAT) ∈ BPP encBits) :
    BPPpath enc ⊆ BPP enc :=
  BPPpath_subset_BPPWithOracle_SAT.trans (BPPWithOracle_eq_BPP hSAT enc).subset

/-- Composing `BPPpath_subset_BPPWithOracle_SAT` with `BPPWithOracle_subset_AMWithOracle` places
`BPPpath` inside `AM^{SAT}` in one line. -/
example {α : Type} {enc : α ↪ List Bool} :
    BPPpath enc ⊆ AMWithOracle (encCNF '' SAT) enc :=
  BPPpath_subset_BPPWithOracle_SAT.trans (BPPWithOracle_subset_AMWithOracle _ enc)

private def stopBit (bit : Bool) : Turing.MultiTapeMachine.Action 0 Bool Bool Empty :=
  .step { inputTape := 0, workTapes := Fin.elim0, output := some bit, state := none }
    Empty.elim Empty.elim

private def advanceBit : Turing.MultiTapeMachine.Action 0 Bool Bool Empty :=
  .step { inputTape := 0, workTapes := Fin.elim0, output := none, state := some true }
    Empty.elim Empty.elim

/-- An input-reading counting machine with variable path lengths (1 and 2): on words starting with
`true` it has 3 accepting paths (one of length 1, two of length 2) and 1 rejecting path; on all
other words it has 1 accepting path and 3 rejecting paths. -/
private def headVarLenMachine : Turing.MultiTapeCTM 0 Bool Bool where
  initial := false
  tr state sym _ _ :=
    let b := sym == some true
    if state then [stopBit (!b), stopBit b, stopBit b] else [stopBit b, advanceBit]

private def headCfg0 (w : List Bool) : Turing.Cfg 0 Bool Bool w :=
  Turing.Cfg.init headVarLenMachine.initial w

private def headCfg1 (w : List Bool) : Turing.Cfg 0 Bool Bool w :=
  (Turing.MultiTapeMachine.Action.emptyOracleEquiv advanceBit).apply (headCfg0 w)

private theorem headVarLenMachine_inputSymbol0 (w : List Bool) :
    (headCfg0 w).inputSymbol = w.head? := by
  cases w with
  | nil => exact Turing.inputSymbol_eq_none_of_boundary (Or.inr rfl)
  | cons b rest => exact Turing.inputSymbolInner 0 (by simp [headCfg0, Turing.Cfg.init]) (by simp)

private theorem headVarLenMachine_inputSymbol1 (w : List Bool) :
    (headCfg1 w).inputSymbol = w.head? := by
  cases w with
  | nil =>
    exact Turing.inputSymbol_eq_none_of_boundary (Or.inr (by
      simp [headCfg1, headCfg0, advanceBit, Turing.Action.apply, Turing.Cfg.init,
        Turing.MultiTapeMachine.Action.emptyOracleEquiv]))
  | cons b rest =>
    exact Turing.inputSymbolInner 0 (by
      simp [headCfg1, headCfg0, advanceBit, Turing.Action.apply, Turing.Cfg.init,
        Turing.MultiTapeMachine.Action.emptyOracleEquiv]) (by simp)

private theorem head?_beq_true (w : List Bool) : (w.head? == some true) = w.headD false := by
  cases w with
  | nil => rfl
  | cons b rest => cases b <;> rfl

private theorem headVarLenMachine_actions0 (w : List Bool) :
    headVarLenMachine.actions (headCfg0 w) =
      [Turing.MultiTapeMachine.Action.emptyOracleEquiv (stopBit (w.headD false)),
        Turing.MultiTapeMachine.Action.emptyOracleEquiv advanceBit] := by
  have hst : (headCfg0 w).state = some false := rfl
  simp [Turing.MultiTapeCTM.actions, hst, headVarLenMachine,
    headVarLenMachine_inputSymbol0, head?_beq_true]

private theorem headVarLenMachine_actions1 (w : List Bool) :
    headVarLenMachine.actions (headCfg1 w) =
      [Turing.MultiTapeMachine.Action.emptyOracleEquiv (stopBit !(w.headD false)),
        Turing.MultiTapeMachine.Action.emptyOracleEquiv (stopBit (w.headD false)),
        Turing.MultiTapeMachine.Action.emptyOracleEquiv (stopBit (w.headD false))] := by
  have hst : (headCfg1 w).state = some true := by
    simp [headCfg1, advanceBit, Turing.Action.apply,
      Turing.MultiTapeMachine.Action.emptyOracleEquiv]
  simp [Turing.MultiTapeCTM.actions, hst, headVarLenMachine,
    headVarLenMachine_inputSymbol1, head?_beq_true]

private theorem headVarLenMachine_run0 (w : List Bool) :
    headVarLenMachine.runBranch (headCfg0 w) [0] =
      some ((Turing.MultiTapeMachine.Action.emptyOracleEquiv
        (stopBit (w.headD false))).apply (headCfg0 w)) := by
  rw [Turing.MultiTapeCTM.runBranch_cons, Turing.MultiTapeCTM.step?, headVarLenMachine_actions0]
  rfl

private theorem headVarLenMachine_step01 (w : List Bool) :
    headVarLenMachine.step? (headCfg0 w) 1 = some (headCfg1 w) := by
  rw [Turing.MultiTapeCTM.step?, headVarLenMachine_actions0]
  rfl

private theorem headVarLenMachine_run10 (w : List Bool) :
    headVarLenMachine.runBranch (headCfg0 w) [1, 0] =
      some ((Turing.MultiTapeMachine.Action.emptyOracleEquiv
        (stopBit !(w.headD false))).apply (headCfg1 w)) := by
  rw [Turing.MultiTapeCTM.runBranch_cons, headVarLenMachine_step01, Option.bind_some,
    Turing.MultiTapeCTM.runBranch_cons, Turing.MultiTapeCTM.step?, headVarLenMachine_actions1]
  rfl

private theorem headVarLenMachine_run11 (w : List Bool) :
    headVarLenMachine.runBranch (headCfg0 w) [1, 1] =
      some ((Turing.MultiTapeMachine.Action.emptyOracleEquiv
        (stopBit (w.headD false))).apply (headCfg1 w)) := by
  rw [Turing.MultiTapeCTM.runBranch_cons, headVarLenMachine_step01, Option.bind_some,
    Turing.MultiTapeCTM.runBranch_cons, Turing.MultiTapeCTM.step?, headVarLenMachine_actions1]
  rfl

private theorem headVarLenMachine_run12 (w : List Bool) :
    headVarLenMachine.runBranch (headCfg0 w) [1, 2] =
      some ((Turing.MultiTapeMachine.Action.emptyOracleEquiv
        (stopBit (w.headD false))).apply (headCfg1 w)) := by
  rw [Turing.MultiTapeCTM.runBranch_cons, headVarLenMachine_step01, Option.bind_some,
    Turing.MultiTapeCTM.runBranch_cons, Turing.MultiTapeCTM.step?, headVarLenMachine_actions1]
  rfl

private theorem headVarLenMachine_branches (w : List Bool) :
    headVarLenMachine.branches 2 (headCfg0 w) = {[0], [1, 0], [1, 1], [1, 2]} := by
  have hstop (b : Bool) (c : Turing.Cfg 0 Bool Bool w) :
      ((Turing.MultiTapeMachine.Action.emptyOracleEquiv (stopBit b)).apply c).Halted := by
    simp [Turing.Cfg.Halted, stopBit, Turing.Action.apply,
      Turing.MultiTapeMachine.Action.emptyOracleEquiv]
  ext choices
  rw [Turing.MultiTapeCTM.mem_branches_iff]
  constructor
  · rintro ⟨hlen, final, hrun, hhalted⟩
    cases choices with
    | nil =>
      simp only [Turing.MultiTapeCTM.runBranch_nil, Option.some.injEq] at hrun
      subst hrun
      simp [Turing.Cfg.Halted, headCfg0, Turing.Cfg.init] at hhalted
    | cons i rest =>
      rw [Turing.MultiTapeCTM.runBranch_cons] at hrun
      obtain ⟨next, hstep, hrest⟩ := Option.bind_eq_some_iff.mp hrun
      simp only [Turing.MultiTapeCTM.step?, headVarLenMachine_actions0] at hstep
      match i with
      | 0 =>
        simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hstep
        subst hstep
        rw [headVarLenMachine.runBranch_of_halted (hstop _ _)] at hrest
        split_ifs at hrest with hr
        subst hr
        simp
      | 1 =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
          Option.some.injEq] at hstep
        subst hstep
        change headVarLenMachine.runBranch (headCfg1 w) rest = some final at hrest
        cases rest with
        | nil =>
          simp only [Turing.MultiTapeCTM.runBranch_nil, Option.some.injEq] at hrest
          subst hrest
          simp [Turing.Cfg.Halted, headCfg1, advanceBit, Turing.Action.apply,
            Turing.MultiTapeMachine.Action.emptyOracleEquiv] at hhalted
        | cons j rest' =>
          have hnil : rest' = [] := by
            simp only [List.length_cons] at hlen
            exact List.eq_nil_of_length_eq_zero (by omega)
          subst hnil
          rw [Turing.MultiTapeCTM.runBranch_cons] at hrest
          obtain ⟨next2, hstep2, _⟩ := Option.bind_eq_some_iff.mp hrest
          simp only [Turing.MultiTapeCTM.step?, headVarLenMachine_actions1] at hstep2
          match j with
          | 0 => simp
          | 1 => simp
          | 2 => simp
          | _ + 3 => simp at hstep2
      | _ + 2 => simp at hstep
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact ⟨by decide, _, headVarLenMachine_run0 w, hstop _ _⟩
    · exact ⟨by decide, _, headVarLenMachine_run10 w, hstop _ _⟩
    · exact ⟨by decide, _, headVarLenMachine_run11 w, hstop _ _⟩
    · exact ⟨by decide, _, headVarLenMachine_run12 w, hstop _ _⟩

private theorem headVarLenMachine_counts (w : List Bool) :
    headVarLenMachine.acceptCount 2 (headCfg0 w) = (if w.headD false then 3 else 1) ∧
    headVarLenMachine.rejectCount 2 (headCfg0 w) = (if w.headD false then 1 else 3) := by
  have hout (b : Bool) (c : Turing.Cfg 0 Bool Bool w) :
      ((Turing.MultiTapeMachine.Action.emptyOracleEquiv (stopBit b)).apply c).output =
        c.output ++ [b] := by
    simp [stopBit, Turing.Action.apply, Turing.MultiTapeMachine.Action.emptyOracleEquiv]
  have hout0 : (headCfg0 w).output = [] := rfl
  have hout1 : (headCfg1 w).output = [] := by
    simp [headCfg1, headCfg0, advanceBit, Turing.Action.apply, Turing.Cfg.init,
      Turing.MultiTapeMachine.Action.emptyOracleEquiv]
  have hacc :
      headVarLenMachine.acceptCount 2 (headCfg0 w) = if w.headD false then 3 else 1 := by
    simp only [Turing.MultiTapeCTM.acceptCount, Turing.MultiTapeCTM.branchCount,
      headVarLenMachine_branches, Finset.filter_insert, Finset.filter_singleton,
      headVarLenMachine_run0, headVarLenMachine_run10, headVarLenMachine_run11,
      headVarLenMachine_run12, Option.any_some, hout, hout0, hout1, List.nil_append]
    cases w.headD false <;> decide
  refine ⟨hacc, ?_⟩
  have hsum := headVarLenMachine.acceptCount_add_rejectCount 2 (headCfg0 w)
  rw [headVarLenMachine_branches, hacc] at hsum
  have hcard : ({[0], [1, 0], [1, 1], [1, 2]} : Finset (List ℕ)).card = 4 := by decide
  rw [hcard] at hsum
  cases hb : w.headD false
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hsum ⊢
    omega
  · simp only [hb, ↓reduceIte] at hsum ⊢
    omega

/-- Concrete variable-path-length `MultiTapeCTM` witness: `{w | w.headD false = true}` lies in
`BPPpath encBits` via `mem_BPPpath_of_machine`, hence in `BPPWithOracle (encCNF '' SAT) encBits`
via `BPPpath_subset_BPPWithOracle_SAT` and in `BP·P^{SAT}` via `BPOp_PWithOracle`. -/
example :
    {w : List Bool | w.headD false = true} ∈ BPPWithOracle (encCNF '' SAT) encBits ∧
    {w : List Bool | w.headD false = true} ∈
      BPOp encBits (PWithOracle (encCNF '' SAT) (encProd encBits encBits)) := by
  have hmem : {w : List Bool | w.headD false = true} ∈ BPPpath encBits := by
    refine mem_BPPpath_of_machine headVarLenMachine (Polynomial.C 2) (fun w => ?_)
    have ⟨hacc, hrej⟩ := headVarLenMachine_counts w
    simp only [Polynomial.eval_C, encBits_apply, Set.mem_ofPred_eq]
    change 0 < headVarLenMachine.acceptCount 2 (headCfg0 w) +
          headVarLenMachine.rejectCount 2 (headCfg0 w) ∧
      (w.headD false = true →
        3 * headVarLenMachine.rejectCount 2 (headCfg0 w) ≤
          headVarLenMachine.acceptCount 2 (headCfg0 w)) ∧
      (¬w.headD false = true →
        3 * headVarLenMachine.acceptCount 2 (headCfg0 w) ≤
          headVarLenMachine.rejectCount 2 (headCfg0 w))
    rw [hacc, hrej]
    cases w.headD false <;> simp
  have hBPP : {w : List Bool | w.headD false = true} ∈ BPPWithOracle (encCNF '' SAT) encBits :=
    BPPpath_subset_BPPWithOracle_SAT hmem
  exact ⟨hBPP, BPOp_PWithOracle.symm ▸ hBPP⟩

end BPPpath

end CslibFrontierTests.ApproximateCounting
