/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (non-vacuity witnesses for BorodinCookSorting.lean)

public import CslibFrontier.Init
import CslibFrontier.Computability.BranchingProgram.BorodinCookSorting
import Mathlib.Tactic.FinCases

/-!
# Tests for `CslibFrontier.Computability.BranchingProgram.BorodinCookSorting`

Concrete non-vacuity witnesses exercising:
* `MultiOutputBranchingProgram.Graph.exists_program_runsInTime` compiling concrete 10-node
  2-element sorting graphs (`n = 2, R = 8`, time `≤ 2`) for both word-level and 3-bit bit-stream
  outputs, instantiating `orderedSorting_timeSpace_lower_bound` and
  `bitStream_orderedSorting_timeSpace_lower_bound` non-vacuously;
* `MultiOutputBranchingProgram.ofBranchingProgram` embedding a single-bit `BranchingProgram`;
* `Turing.MultiTapeTM.exists_multiOutputBranchingProgram_runsInTime`,
  `Turing.MultiTapeTM.orderedSorting_timeSpace_lower_bound`, and
  `Turing.MultiTapeTM.orderedSorting_linearSpace_lower_bound` on both a `T = 0` halting
  machine and a `T = 12` 0-tape 2-element sorting `MultiTapeTM` (`n = 2, R = 8, b = 3, s = 0`)
  exercising `.branch`, `stepEmit`, and multi-bit sorted output emission;
* `sortedList` and `encodeWordVec`/`encodeSortedList` concrete evaluation checks.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.BranchingProgramBorodinCookSorting

open Cslib.BranchingPrograms

/-! ### Concrete 2-element `R`-way sorting branching programs (`n = 2`, `R = 8`) -/

private theorem sortedList_fin2 {R : ℕ} (x : Fin 2 → Fin R) :
    sortedList x = if x 0 ≤ x 1 then [x 0, x 1] else [x 1, x 0] := by
  have hof : List.ofFn x = [x 0, x 1] := by
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.succ_zero_eq_one]
  have hperm : (sortedList x).Perm (if x 0 ≤ x 1 then [x 0, x 1] else [x 1, x 0]) := by
    refine (List.mergeSort_perm _ _).trans ?_
    rw [hof]
    split_ifs
    · exact List.Perm.refl _
    · exact List.Perm.swap _ _ []
  have hms : (sortedList x).Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort (le := fun a b : Fin R => decide (a ≤ b))
      (fun _ _ _ hab hbc => decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a b)
      (List.ofFn x)).imp fun h => of_decide_eq_true h
  have hrhs : (if x 0 ≤ x 1 then [x 0, x 1] else [x 1, x 0]).Pairwise (· ≤ ·) := by
    split_ifs with h
    · exact List.pairwise_pair.2 h
    · exact List.pairwise_pair.2 (le_of_not_ge h)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hms hrhs

/-- Concrete 10-node ranked graph sorting 2 elements in `Fin 8` in 2 queries. -/
private def sort2Graph :
    MultiOutputBranchingProgram.Graph (Fin 2) (Fin 8) (Fin 8) (Option (Fin 8) ⊕ Unit) where
  start := Sum.inl none
  node
    | .inl none => .branch 0 (fun _ => []) (fun a => .inl (some a))
    | .inl (some a) =>
      .branch 1 (fun b => if a ≤ b then [a, b] else [b, a]) (fun _ => .inr ())
    | .inr () => .sink []
  rank
    | .inl none => 2
    | .inl (some _) => 1
    | .inr () => 0
  rank_lt v _ _ _ _ h := by
    rcases v with (_ | _) | _ <;> cases h <;> exact Nat.lt_succ_self _

/-- Non-vacuous instantiation of `Graph.exists_program_runsInTime` and
`orderedSorting_timeSpace_lower_bound` on `sort2Graph` (`n = 2, R = 8, T = 2, size = 10`). -/
example : ∃ P : MultiOutputBranchingProgram (Fin 2) (Fin 8) (Fin 8),
    P.size = 10 ∧ P.RunsInTime 2 ∧ (∀ x, P.eval x = sortedList x) ∧
    2 ^ 2 ≤ 64 * 2 * Nat.clog 2 P.size := by
  obtain ⟨P, hsize, heval, htime⟩ := sort2Graph.exists_program_runsInTime
  have hsort : ∀ x : Fin 2 → Fin 8, P.eval x = sortedList x := fun x => by
    rw [heval x, sort2Graph.evalNode_branch x rfl, sort2Graph.evalNode_branch x rfl,
      sort2Graph.evalNode_sink x rfl, List.nil_append, List.append_nil, sortedList_fin2]
  have hcard : P.size = 10 := by
    rw [hsize]; decide
  exact ⟨P, hcard, htime, hsort,
    orderedSorting_timeSpace_lower_bound (by decide) P htime hsort⟩

/-- Concrete 10-node ranked graph sorting 2 elements in `Fin 8` as 3-bit little-endian words. -/
private def sort2BitGraph :
    MultiOutputBranchingProgram.Graph (Fin 2) (Fin 8) Bool (Option (Fin 8) ⊕ Unit) where
  start := Sum.inl none
  node
    | .inl none => .branch 0 (fun _ => []) (fun a => .inl (some a))
    | .inl (some a) =>
      .branch 1
        (fun b => (if a ≤ b then [a, b] else [b, a]).flatMap fun v =>
          List.ofFn fun r : Fin 3 => v.val.testBit r.val)
        (fun _ => .inr ())
    | .inr () => .sink []
  rank
    | .inl none => 2
    | .inl (some _) => 1
    | .inr () => 0
  rank_lt v _ _ _ _ h := by
    rcases v with (_ | _) | _ <;> cases h <;> exact Nat.lt_succ_self _

/-- Non-vacuous instantiation of `bitStream_orderedSorting_timeSpace_lower_bound` on
`sort2BitGraph` (`n = 2, R = 8, b = 3, T = 2, size = 10`). -/
example : ∃ P : MultiOutputBranchingProgram (Fin 2) (Fin 8) Bool,
    P.size = 10 ∧ P.RunsInTime 2 ∧ (∀ x, P.eval x = encodeSortedList 3 x) ∧
    2 ^ 2 ≤ 128 * 2 * (Nat.clog 2 P.size + Nat.clog 2 3 + 2) := by
  obtain ⟨P, hsize, heval, htime⟩ := sort2BitGraph.exists_program_runsInTime
  have hsort : ∀ x : Fin 2 → Fin 8, P.eval x = encodeSortedList 3 x := fun x => by
    rw [heval x, sort2BitGraph.evalNode_branch x rfl, sort2BitGraph.evalNode_branch x rfl,
      sort2BitGraph.evalNode_sink x rfl, List.nil_append, List.append_nil,
      encodeSortedList, sortedList_fin2]
  have hcard : P.size = 10 := by
    rw [hsize]; decide
  exact ⟨P, hcard, htime, hsort,
    bitStream_orderedSorting_timeSpace_lower_bound (by decide) (by decide) (by decide)
      P htime hsort⟩

/-- Concrete `ofBranchingProgram` witness on a constant `BranchingProgram`. -/
example (x : Fin 2 → Bool) :
    (MultiOutputBranchingProgram.ofBranchingProgram (BranchingProgram.const (Fin 2) Bool true)).eval
      x = [true] :=
  MultiOutputBranchingProgram.eval_ofBranchingProgram _ x

/-- Concrete `Turing.MultiTapeTM.exists_multiOutputBranchingProgram_runsInTime` witness on a
0-tape immediately-halting `MultiTapeTM` (`n = 2, R = 8, b = 3, s = 0, T = 0`). -/
example :
    let tm : Turing.MultiTapeTM 0 Bool Unit :=
      Turing.MultiTapeTM.ofTr () fun _ _ _ =>
        { inputTape := .zero
          workTapes := Fin.elim0
          output := none
          state := none }
    ∃ P : MultiOutputBranchingProgram (Fin 2) (Fin 8) Bool,
      P.RunsInTime 0 ∧
      ∀ x : Fin 2 → Fin 8,
        P.eval x = (tm.runFrom (tm.initCfg (encodeWordVec 3 x)) 0).output := by
  intro tm
  obtain ⟨P, _, htime, heval⟩ :=
    tm.exists_multiOutputBranchingProgram_runsInTime (n := 2) (R := 8) (b := 3)
      (by decide) (by decide) 0 0
  exact ⟨P, htime, fun x => heval x (Turing.MultiTapeNTM.runsInSpace_zero_tapes _ _ _)⟩

/-! ### Concrete `T = 12` 0-tape sorting `MultiTapeTM` witness (`n = 2, R = 8, b = 3`) -/

/-- Decode three little-endian bits into `Fin 8`. -/
private def bitsToFin8 (b0 b1 b2 : Bool) : Fin 8 :=
  ⟨(if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) + 4 * (if b2 then 1 else 0), by
    cases b0 <;> cases b1 <;> cases b2 <;> decide⟩

private theorem bitsToFin8_testBit (a : Fin 8) :
    bitsToFin8 (a.val.testBit 0) (a.val.testBit 1) (a.val.testBit 2) = a := by
  fin_cases a <;> decide

/-- Sorted 6-bit output buffer computed from a 6-bit input buffer representing `Fin 2 → Fin 8`. -/
private def sort2OutBuf (buf : Fin 6 → Bool) : Fin 6 → Bool :=
  let a := bitsToFin8 (buf 0) (buf 1) (buf 2)
  let b := bitsToFin8 (buf 3) (buf 4) (buf 5)
  let lo := if a ≤ b then a else b
  let hi := if a ≤ b then b else a
  fun j => if j.val < 3 then lo.val.testBit j.val else hi.val.testBit (j.val - 3)

/-- 0-tape `MultiTapeTM` sorting `encodeWordVec 3 x` (`x : Fin 2 → Fin 8`) in 12 steps:
reads 6 input bits while scanning right, then emits the 6 sorted bits onto its write-only output
tape. -/
private def sort2TM : Turing.MultiTapeTM 0 Bool (Bool × Fin 6 × (Fin 6 → Bool)) :=
  Turing.MultiTapeTM.ofTr (false, 0, fun _ => false) fun st inp _ =>
    match st with
    | (false, k, buf) =>
      let buf' := Function.update buf k (inp.getD false)
      if hk : k.val < 5 then
        { inputTape := .pos
          workTapes := Fin.elim0
          output := none
          state := some (false, ⟨k.val + 1, by omega⟩, buf') }
      else
        { inputTape := .zero
          workTapes := Fin.elim0
          output := none
          state := some (true, 0, sort2OutBuf buf') }
    | (true, k, outBuf) =>
      { inputTape := .zero
        workTapes := Fin.elim0
        output := some (outBuf k)
        state := if hk : k.val < 5 then some (true, ⟨k.val + 1, by omega⟩, outBuf) else none }

private theorem sort2TM_runFrom_12_output (x : Fin 2 → Fin 8) :
    (sort2TM.runFrom (sort2TM.initCfg (encodeWordVec 3 x)) 12).output =
      encodeSortedList 3 x := by
  set w : List Bool := encodeWordVec 3 x
  have hw_eq : w = [(x 0).val.testBit 0, (x 0).val.testBit 1, (x 0).val.testBit 2,
      (x 1).val.testBit 0, (x 1).val.testBit 1, (x 1).val.testBit 2] := by
    simp only [w, encodeWordVec, List.ofFn_succ, List.ofFn_zero, List.flatMap_cons,
      List.flatMap_nil, List.cons_append, List.nil_append, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.val_zero, Fin.val_succ]
  have hw_len : w.length = 6 := by rw [hw_eq]; rfl
  let prefBuf (t : ℕ) : Fin 6 → Bool := fun j =>
    if j.val < t then w[j.val]'(by omega) else false
  have hread : ∀ t : ℕ, (ht : t ≤ 5) →
      let c := sort2TM.runFrom (sort2TM.initCfg w) t
      c.state = some (false, ⟨t, by omega⟩, prefBuf t) ∧
      c.inputPos.val = t + 1 ∧
      c.output = [] := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨?_, rfl, rfl⟩
      exact congrArg some (Prod.ext rfl (Prod.ext rfl
        (funext fun j => by simp only [prefBuf, Nat.not_lt_zero, ↓reduceIte]; rfl)))
    | succ t ih =>
      intro ht
      obtain ⟨hst, hpos, hout⟩ := ih (by omega)
      set c := sort2TM.runFrom (sort2TM.initCfg w) t
      have hstep_eq : sort2TM.runFrom (sort2TM.initCfg w) (t + 1) = sort2TM.step c :=
        Function.iterate_succ_apply' _ _ _
      have hinp : c.inputSymbol = some (w[t]'(by omega)) :=
        Turing.inputSymbolInner t (by omega) (by omega)
      have hbuf : Function.update (prefBuf t) ⟨t, by omega⟩ (w[t]'(by omega)) =
          prefBuf (t + 1) := by
        funext j
        by_cases hj : j = ⟨t, by omega⟩
        · subst hj
          simp only [Function.update_self, prefBuf, Nat.lt_succ_self, ↓reduceIte]
        · have hne : j.val ≠ t := fun h => hj (Fin.ext h)
          rw [Function.update_of_ne hj]
          simp only [prefBuf]
          split_ifs <;> first | rfl | omega
      rw [hstep_eq, Turing.MultiTapeTM.step_of_state hst]
      simp only [sort2TM, Turing.MultiTapeTM.tr_ofTr, hinp, Option.getD_some,
        show t < 5 by omega, ↓reduceDIte, hbuf]
      refine ⟨rfl, ?_, by rw [Turing.Action.apply_output, hout]; rfl⟩
      rw [Turing.Action.apply_inputPos]
      dsimp only
      have hmv := Turing.val_moveInputPos_eq c.inputPos .pos
      simp only [SignType.pos_eq_one, SignType.coe_one, hpos, hw_len] at hmv
      have hgoal : ((Turing.moveInputPos c.inputPos SignType.pos).val : ℤ) = (t + 1 + 1 : ℕ) := by
        rw [SignType.pos_eq_one, hmv]; omega
      exact_mod_cast hgoal
  obtain ⟨hst5, hpos5, hout5⟩ := hread 5 le_rfl
  set c5 := sort2TM.runFrom (sort2TM.initCfg w) 5
  have hinp5 : c5.inputSymbol = some (w[5]'(by omega)) :=
    Turing.inputSymbolInner 5 (by omega) (by omega)
  have hbuf6 : Function.update (prefBuf 5) ⟨5, by omega⟩ (w[5]'(by omega)) = prefBuf 6 := by
    funext j
    by_cases hj : j = ⟨5, by omega⟩
    · subst hj
      simp only [Function.update_self, prefBuf, show 5 < 6 by omega, ↓reduceIte]
    · have hne : j.val ≠ 5 := fun h => hj (Fin.ext h)
      rw [Function.update_of_ne hj]
      simp only [prefBuf]
      split_ifs <;> first | rfl | omega
  set g : Fin 6 → Bool := sort2OutBuf (prefBuf 6)
  have hc6 :
      let c6 := sort2TM.runFrom (sort2TM.initCfg w) 6
      c6.state = some (true, 0, g) ∧ c6.output = [] := by
    have hstep_eq : sort2TM.runFrom (sort2TM.initCfg w) 6 = sort2TM.step c5 :=
      Function.iterate_succ_apply' _ 5 _
    rw [hstep_eq, Turing.MultiTapeTM.step_of_state hst5]
    simp only [sort2TM, Turing.MultiTapeTM.tr_ofTr, hinp5, Option.getD_some,
      show ¬ (5 : ℕ) < 5 by omega, ↓reduceDIte, hbuf6, g]
    exact ⟨rfl, by rw [Turing.Action.apply_output, hout5]; rfl⟩
  have hemit_step (m : ℕ) (hm : m < 5) (c : Turing.Cfg 0 Bool _ w)
      (hst : c.state = some (true, ⟨m, by omega⟩, g)) :
      (sort2TM.step c).state = some (true, ⟨m + 1, by omega⟩, g) ∧
      (sort2TM.step c).output = c.output ++ [g ⟨m, by omega⟩] := by
    rw [Turing.MultiTapeTM.step_of_state hst]
    simp only [sort2TM, Turing.MultiTapeTM.tr_ofTr, hm, ↓reduceDIte]
    exact ⟨rfl, by rw [Turing.Action.apply_output]; rfl⟩
  have hemit_last (c : Turing.Cfg 0 Bool _ w) (hst : c.state = some (true, ⟨5, by omega⟩, g)) :
      (sort2TM.step c).output = c.output ++ [g ⟨5, by omega⟩] := by
    rw [Turing.MultiTapeTM.step_of_state hst]
    simp only [sort2TM, Turing.MultiTapeTM.tr_ofTr, show ¬ (5 : ℕ) < 5 by omega, ↓reduceDIte]
    rw [Turing.Action.apply_output]; rfl
  have hstep_it (k : ℕ) :
      sort2TM.runFrom (sort2TM.initCfg w) (k + 1) =
        sort2TM.step (sort2TM.runFrom (sort2TM.initCfg w) k) :=
    Function.iterate_succ_apply' _ k _
  obtain ⟨hst6, hout6⟩ := hc6
  obtain ⟨hst7, hout7⟩ := hemit_step 0 (by omega) _ hst6
  rw [← hstep_it 6] at hst7 hout7
  obtain ⟨hst8, hout8⟩ := hemit_step 1 (by omega) _ hst7
  rw [← hstep_it 7] at hst8 hout8
  obtain ⟨hst9, hout9⟩ := hemit_step 2 (by omega) _ hst8
  rw [← hstep_it 8] at hst9 hout9
  obtain ⟨hst10, hout10⟩ := hemit_step 3 (by omega) _ hst9
  rw [← hstep_it 9] at hst10 hout10
  obtain ⟨hst11, hout11⟩ := hemit_step 4 (by omega) _ hst10
  rw [← hstep_it 10] at hst11 hout11
  have hout12 := hemit_last _ hst11
  rw [← hstep_it 11] at hout12
  rw [hout12, hout11, hout10, hout9, hout8, hout7, hout6]
  have hp0 : prefBuf 6 0 = (x 0).val.testBit 0 := by simp only [prefBuf, hw_eq]; rfl
  have hp1 : prefBuf 6 1 = (x 0).val.testBit 1 := by simp only [prefBuf, hw_eq]; rfl
  have hp2 : prefBuf 6 2 = (x 0).val.testBit 2 := by simp only [prefBuf, hw_eq]; rfl
  have hp3 : prefBuf 6 3 = (x 1).val.testBit 0 := by simp only [prefBuf, hw_eq]; rfl
  have hp4 : prefBuf 6 4 = (x 1).val.testBit 1 := by simp only [prefBuf, hw_eq]; rfl
  have hp5 : prefBuf 6 5 = (x 1).val.testBit 2 := by simp only [prefBuf, hw_eq]; rfl
  have ha : bitsToFin8 (prefBuf 6 0) (prefBuf 6 1) (prefBuf 6 2) = x 0 := by
    rw [hp0, hp1, hp2, bitsToFin8_testBit]
  have hb : bitsToFin8 (prefBuf 6 3) (prefBuf 6 4) (prefBuf 6 5) = x 1 := by
    rw [hp3, hp4, hp5, bitsToFin8_testBit]
  simp only [List.nil_append, List.cons_append, encodeSortedList, sortedList_fin2]
  split_ifs with hle
  · simp only [g, sort2OutBuf, ha, hb, hle, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
      List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append, Fin.val_zero]
    rfl
  · simp only [g, sort2OutBuf, ha, hb, hle, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
      List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append, Fin.val_zero]
    rfl

/-- Concrete `T = 12 ≥ 1` non-vacuity witness exercising `.branch` and `stepEmit` in
`Turing.MultiTapeTM.exists_multiOutputBranchingProgram_runsInTime`, together with
`Turing.MultiTapeTM.orderedSorting_timeSpace_lower_bound` and
`Turing.MultiTapeTM.orderedSorting_linearSpace_lower_bound`, on `sort2TM`
(`n = 2, R = 8, b = 3, s = 0, T = 12`). -/
example :
    ∃ P : MultiOutputBranchingProgram (Fin 2) (Fin 8) Bool,
      P.RunsInTime 12 ∧
      (∀ x : Fin 2 → Fin 8, P.eval x = encodeSortedList 3 x) ∧
      2 ^ 2 ≤ 128 * 12 *
        (Nat.clog 2 ((12 + 1) * (2 * 3 + 2) *
          Fintype.card (Turing.BoundedStorage Bool (Bool × Fin 6 × (Fin 6 → Bool))
            (fun _ : Fin 0 => 0)) * 3) + Nat.clog 2 3 + 2) ∧
      2 ^ 2 ≤ 128 * 12 *
        (Turing.storageBoundExp Bool 0 * (0 + 1) * 0 +
          Nat.clog 2 (Turing.storageBoundBase Bool (Bool × Fin 6 × (Fin 6 → Bool)) 0) +
          Nat.clog 2 (12 + 1) + Nat.clog 2 (2 * 3 + 2) + Nat.clog 2 3 + 4) := by
  have hspace : ∀ x : Fin 2 → Fin 8, sort2TM.RunsInSpace (encodeWordVec 3 x) 0 :=
    fun x => Turing.MultiTapeNTM.runsInSpace_zero_tapes _ _ _
  obtain ⟨P, _, htime, heval⟩ :=
    sort2TM.exists_multiOutputBranchingProgram_runsInTime (n := 2) (R := 8) (b := 3)
      (by decide) (by decide) 0 12
  exact ⟨P, htime, fun x => (heval x (hspace x)).trans (sort2TM_runFrom_12_output x),
    Turing.MultiTapeTM.orderedSorting_timeSpace_lower_bound sort2TM
      (by decide) (by decide) (by decide) hspace sort2TM_runFrom_12_output,
    Turing.MultiTapeTM.orderedSorting_linearSpace_lower_bound sort2TM
      (by decide) (by decide) (by decide) hspace sort2TM_runFrom_12_output⟩

/-- Concrete `encodeWordVec` and `encodeSortedList` check on `![5, 2] : Fin 2 → Fin 8` (`b = 3`). -/
example :
    encodeWordVec 3 (![(5 : Fin 8), (2 : Fin 8)]) = [true, false, true, false, true, false] ∧
    encodeSortedList 3 (![(5 : Fin 8), (2 : Fin 8)]) = [false, true, false, true, false, true] := by
  refine ⟨by decide, ?_⟩
  have hs : sortedList (![(5 : Fin 8), (2 : Fin 8)]) = [(2 : Fin 8), (5 : Fin 8)] := by
    rw [sortedList_fin2]
    decide
  rw [encodeSortedList, hs]
  decide

end CslibFrontierTests.BranchingProgramBorodinCookSorting
