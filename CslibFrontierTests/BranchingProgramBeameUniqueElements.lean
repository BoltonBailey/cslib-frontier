/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.BranchingProgram.BeameUniqueElements
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# Tests for `CslibFrontier.Computability.BranchingProgram.BeameUniqueElements`

Strict-`module` non-vacuity witnesses exercising:
* Positive and negative boundary checks on `IsUniqueVal`, `uniqueIndicator`, and `encodeValList`;
* `Cslib.BranchingPrograms.beame_uniqueElements_timeSpace_lower_bound` on an explicit 4-node
  arbitrary-order value-stream branching program (`n = 2, R = 2, T = 2`) and
  `Cslib.BranchingPrograms.beame_uniqueElements_sq_range_timeSpace_lower_bound` on an explicit
  6-node program (`n = 2, R = 4, T = 2`);
* `Cslib.BranchingPrograms.beame_uniqueIndicator_timeSpace_lower_bound` on an explicit 4-node
  `uniqueIndicator` bit-stream program (`n = 2, R = 2, T = 2`);
* `Cslib.BranchingPrograms.beame_bitStream_uniqueElements_timeSpace_lower_bound` on an explicit
  4-node 1-bit arbitrary-order value-stream program (`n = 2, R = 2, b = 1, T = 2`);
* `Turing.MultiTapeTM.beame_uniqueIndicator_timeSpace_lower_bound`,
  `Turing.MultiTapeTM.beame_uniqueIndicator_linearSpace_lower_bound`,
  `Turing.MultiTapeTM.beame_uniqueElements_timeSpace_lower_bound`, and
  `Turing.MultiTapeTM.beame_uniqueElements_linearSpace_lower_bound` on explicit 0-tape
  3-step Turing machines (`n = 2, R = 2, b = 1, s = 0, T = 3`).
-/

public section

namespace CslibFrontierTests.BranchingProgramBeameUniqueElements

open Cslib.BranchingPrograms

/-! ### Specification checks (both unique and duplicate boundary inputs) -/

/-- Boundary sanity checks on `IsUniqueVal`, `uniqueIndicator`, and `encodeValList`
(covering duplicate, unique, and absent values). -/
theorem witness_specifications :
    ¬ IsUniqueVal (![(0 : Fin 3), (1 : Fin 3), (0 : Fin 3)]) 0 ∧
    IsUniqueVal (![(0 : Fin 3), (1 : Fin 3), (0 : Fin 3)]) 1 ∧
    ¬ IsUniqueVal (![(0 : Fin 3), (1 : Fin 3), (0 : Fin 3)]) 2 ∧
    uniqueIndicator (![(0 : Fin 3), (1 : Fin 3), (0 : Fin 3)]) = [false, true, false] ∧
    encodeValList 2 [(1 : Fin 3), (2 : Fin 3)] = [true, false, false, true] ∧
    (encodeValList 2 [(1 : Fin 3), (2 : Fin 3)]).length = 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isUniqueVal_iff_existsUnique]
    simp only [ExistsUnique]
    decide
  · rw [isUniqueVal_iff_existsUnique]
    simp only [ExistsUnique]
    decide
  · rw [isUniqueVal_iff_existsUnique]
    simp only [ExistsUnique]
    decide
  · refine List.ext_getElem (by
        rw [length_uniqueIndicator]
        rfl) fun i hi _ => ?_
    rw [length_uniqueIndicator] at hi
    rw [getElem_uniqueIndicator _ _ hi]
    interval_cases i
    · rw [show (⟨0, hi⟩ : Fin 3) = 0 from rfl]
      simp only [List.getElem_cons_zero, decide_eq_false_iff_not, isUniqueVal_iff_existsUnique,
        ExistsUnique]
      decide
    · rw [show (⟨1, hi⟩ : Fin 3) = 1 from rfl]
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, decide_eq_true_eq,
        isUniqueVal_iff_existsUnique, ExistsUnique]
      decide
    · rw [show (⟨2, hi⟩ : Fin 3) = 2 from rfl]
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, decide_eq_false_iff_not,
        isUniqueVal_iff_existsUnique, ExistsUnique]
      decide
  · rw [encodeValList_cons, encodeValList_cons, encodeValList_nil]
    decide
  · rw [length_encodeValList]
    rfl

/-! ### Explicit `(R + 2)`-node arbitrary-order `n = 2` value-stream branching program -/

private def uniq2ValStep (R : ℕ) (k : ℕ) (_hk : k < R + 2) :
    MultiOutputBranchingProgram.Step (Fin 2) (Fin R) (Fin R) (Fin k) :=
  if _h0 : k = 0 then
    .sink []
  else if _hR : k ≤ R then
    let a : Fin R := ⟨k - 1, by omega⟩
    .branch 1 (fun b => if a = b then [] else [a, b]) (fun _ => ⟨0, by omega⟩)
  else
    .branch 0 (fun _ => []) (fun a => ⟨a.val + 1, by omega⟩)

private def uniq2ValBP (R : ℕ) : MultiOutputBranchingProgram (Fin 2) (Fin R) (Fin R) where
  size := R + 2
  nodes := MultiOutputBranchingProgram.Nodes.ofFn (uniq2ValStep R)
  start := ⟨R + 1, by omega⟩

private theorem uniq2ValBP_eval {R : ℕ} (x : Fin 2 → Fin R) :
    (uniq2ValBP R).eval x = if x 0 = x 1 then [] else [x 0, x 1] := by
  dsimp only [uniq2ValBP, MultiOutputBranchingProgram.eval]
  have h1 := MultiOutputBranchingProgram.Nodes.eval_ofFn_branch x (uniq2ValStep R) (R + 1)
    (by omega) (i := 0) (em := fun _ => []) (next := fun a => ⟨a.val + 1, by omega⟩)
    (by
      dsimp only [uniq2ValStep]
      rw [dite_eq_right (by omega), dite_eq_right (by omega)])
  rw [h1, List.nil_append]
  have h2 := MultiOutputBranchingProgram.Nodes.eval_ofFn_branch x (uniq2ValStep R)
    ((x 0).val + 1) (by omega) (i := 1)
    (em := fun b => if x 0 = b then [] else [x 0, b]) (next := fun _ => ⟨0, by omega⟩)
    (by
      dsimp only [uniq2ValStep]
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      simp only [Nat.add_sub_cancel, Fin.eta])
  have h3 := MultiOutputBranchingProgram.Nodes.eval_ofFn_sink x (uniq2ValStep R) 0 (by omega)
    (out := []) (by
      dsimp only [uniq2ValStep]
      rw [dite_eq_left rfl])
  have hcast1 : (⟨(x 0).val + 1, (by omega : (x 0).val + 1 < R + 1)⟩ : Fin (R + 1)).castLE
      (by omega : R + 1 ≤ R + 2) = ⟨(x 0).val + 1, by omega⟩ := rfl
  have hcast0 : (⟨0, (by omega : 0 < (x 0).val + 1)⟩ : Fin ((x 0).val + 1)).castLE
      (by omega : (x 0).val + 1 ≤ R + 2) = ⟨0, by omega⟩ := rfl
  rw [hcast1, h2, hcast0, h3, List.append_nil]

private theorem uniq2ValBP_runsInTime (R : ℕ) : (uniq2ValBP R).RunsInTime 2 := by
  intro x
  dsimp only [uniq2ValBP, MultiOutputBranchingProgram.evalTime]
  have h1 := MultiOutputBranchingProgram.Nodes.evalTime_ofFn_branch x (uniq2ValStep R) (R + 1)
    (by omega) (i := 0) (em := fun _ => []) (next := fun a => ⟨a.val + 1, by omega⟩)
    (by
      dsimp only [uniq2ValStep]
      rw [dite_eq_right (by omega), dite_eq_right (by omega)])
  have h2 := MultiOutputBranchingProgram.Nodes.evalTime_ofFn_branch x (uniq2ValStep R)
    ((x 0).val + 1) (by omega) (i := 1)
    (em := fun b => if x 0 = b then [] else [x 0, b]) (next := fun _ => ⟨0, by omega⟩)
    (by
      dsimp only [uniq2ValStep]
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      simp only [Nat.add_sub_cancel, Fin.eta])
  have h3 := MultiOutputBranchingProgram.Nodes.evalTime_ofFn_sink x (uniq2ValStep R) 0 (by omega)
    (out := []) (by
      dsimp only [uniq2ValStep]
      rw [dite_eq_left rfl])
  have hcast1 : (⟨(x 0).val + 1, (by omega : (x 0).val + 1 < R + 1)⟩ : Fin (R + 1)).castLE
      (by omega : R + 1 ≤ R + 2) = ⟨(x 0).val + 1, by omega⟩ := rfl
  have hcast0 : (⟨0, (by omega : 0 < (x 0).val + 1)⟩ : Fin ((x 0).val + 1)).castLE
      (by omega : (x 0).val + 1 ≤ R + 2) = ⟨0, by omega⟩ := rfl
  rw [h1, hcast1, h2, hcast0, h3]

private theorem isUniqueVal_fin2_iff {R : ℕ} (x : Fin 2 → Fin R) (v : Fin R) :
    IsUniqueVal x v ↔ x 0 ≠ x 1 ∧ (v = x 0 ∨ v = x 1) := by
  rw [isUniqueVal_iff_existsUnique]
  constructor
  · rintro ⟨i, rfl, huniq⟩
    fin_cases i
    · exact ⟨fun h => absurd (huniq 1 h.symm) (by decide), Or.inl rfl⟩
    · exact ⟨fun h => absurd (huniq 0 h) (by decide), Or.inr rfl⟩
  · rintro ⟨hne, rfl | rfl⟩
    · exact ⟨0, rfl, fun j hj => by fin_cases j <;> [rfl; exact absurd hj.symm hne]⟩
    · exact ⟨1, rfl, fun j hj => by fin_cases j <;> [exact absurd hj hne; rfl]⟩

private theorem uniqueIndicator_fin2 {R : ℕ} (x : Fin 2 → Fin R) :
    uniqueIndicator x = [decide (x 0 ≠ x 1), decide (x 0 ≠ x 1)] := by
  refine List.ext_getElem (by
      rw [length_uniqueIndicator]
      rfl) fun i hi _ => ?_
  rw [length_uniqueIndicator] at hi
  rw [getElem_uniqueIndicator _ _ hi]
  interval_cases i
  · simp only [List.getElem_cons_zero, decide_eq_decide]
    rw [isUniqueVal_fin2_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, Or.inl rfl⟩⟩
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero, decide_eq_decide]
    rw [isUniqueVal_fin2_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, Or.inr rfl⟩⟩

/-- Non-vacuous instantiations of `beame_uniqueElements_timeSpace_lower_bound` (`n = 2, R = 2`,
4 nodes, `T = 2`) and `beame_uniqueElements_sq_range_timeSpace_lower_bound` (`n = 2, R = 4`,
6 nodes, `T = 2`). -/
theorem witness_uniqueElements_bp :
    (∃ P : MultiOutputBranchingProgram (Fin 2) (Fin 2) (Fin 2),
      P.size = 4 ∧ P.RunsInTime 2 ∧ (∀ x v, v ∈ P.eval x ↔ IsUniqueVal x v) ∧
      2 ^ 2 ≤ 64 * 2 * (Nat.clog 2 P.size + 3)) ∧
    (∃ P : MultiOutputBranchingProgram (Fin 2) (Fin 4) (Fin 4),
      P.size = 6 ∧ P.RunsInTime 2 ∧ (∀ x v, v ∈ P.eval x ↔ IsUniqueVal x v) ∧
      2 ^ 2 ≤ 64 * 2 * (Nat.clog 2 P.size + 3)) := by
  have hcorr : ∀ (R : ℕ) (x : Fin 2 → Fin R) (v : Fin R),
      v ∈ (uniq2ValBP R).eval x ↔ IsUniqueVal x v := fun R x v => by
    rw [uniq2ValBP_eval, isUniqueVal_fin2_iff]
    split_ifs with h <;> simp [h]
  exact ⟨⟨uniq2ValBP 2, rfl, uniq2ValBP_runsInTime 2, hcorr 2,
      beame_uniqueElements_timeSpace_lower_bound le_rfl le_rfl (uniq2ValBP 2)
        (uniq2ValBP_runsInTime 2) (hcorr 2)⟩,
    ⟨uniq2ValBP 4, rfl, uniq2ValBP_runsInTime 4, hcorr 4,
      beame_uniqueElements_sq_range_timeSpace_lower_bound le_rfl (uniq2ValBP 4)
        (uniq2ValBP_runsInTime 4) (hcorr 4)⟩⟩

/-! ### Explicit 4-node `uniqueIndicator` and 1-bit stream witnesses (`n = 2, R = 2, b = 1`) -/

private def mkUniq2BoolBP (em0 em1 : Fin 2 → List Bool) :
    MultiOutputBranchingProgram (Fin 2) (Fin 2) Bool where
  size := 4
  nodes :=
    (((MultiOutputBranchingProgram.Nodes.empty.node (.sink [])).node
      (.branch 1 em0 fun _ => 0)).node
      (.branch 1 em1 fun _ => 0)).node
      (.branch 0 (fun _ => []) fun a => if a = 0 then 1 else 2)
  start := 3

private theorem mkUniq2BoolBP_runsInTime (em0 em1 : Fin 2 → List Bool) :
    (mkUniq2BoolBP em0 em1).RunsInTime 2 := fun x => by
  dsimp only [mkUniq2BoolBP, MultiOutputBranchingProgram.evalTime]
  rw [show (3 : Fin 4) = Fin.last 3 from rfl,
    MultiOutputBranchingProgram.Nodes.evalTime_node_last_branch]
  by_cases hx0 : x 0 = 0
  · simp only [hx0, ↓reduceIte]
    rw [show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      MultiOutputBranchingProgram.Nodes.evalTime_node_castSucc,
      MultiOutputBranchingProgram.Nodes.evalTime_node_last_branch,
      show (0 : Fin 1) = Fin.last 0 from rfl,
      MultiOutputBranchingProgram.Nodes.evalTime_node_last_sink]
  · simp only [hx0, ↓reduceIte]
    rw [show (2 : Fin 3) = Fin.last 2 from rfl,
      MultiOutputBranchingProgram.Nodes.evalTime_node_last_branch,
      show (0 : Fin 2) = (Fin.last 0).castSucc from rfl,
      MultiOutputBranchingProgram.Nodes.evalTime_node_castSucc,
      MultiOutputBranchingProgram.Nodes.evalTime_node_last_sink]

private theorem mkUniq2BoolBP_eval (em0 em1 : Fin 2 → List Bool) (x : Fin 2 → Fin 2) :
    (mkUniq2BoolBP em0 em1).eval x = if x 0 = 0 then em0 (x 1) else em1 (x 1) := by
  dsimp only [mkUniq2BoolBP, MultiOutputBranchingProgram.eval]
  rw [show (3 : Fin 4) = Fin.last 3 from rfl,
    MultiOutputBranchingProgram.Nodes.eval_node_last_branch, List.nil_append]
  by_cases hx0 : x 0 = 0
  · simp only [hx0, ↓reduceIte]
    rw [show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      MultiOutputBranchingProgram.Nodes.eval_node_castSucc,
      MultiOutputBranchingProgram.Nodes.eval_node_last_branch,
      show (0 : Fin 1) = Fin.last 0 from rfl,
      MultiOutputBranchingProgram.Nodes.eval_node_last_sink, List.append_nil]
  · simp only [hx0, ↓reduceIte]
    rw [show (2 : Fin 3) = Fin.last 2 from rfl,
      MultiOutputBranchingProgram.Nodes.eval_node_last_branch,
      show (0 : Fin 2) = (Fin.last 0).castSucc from rfl,
      MultiOutputBranchingProgram.Nodes.eval_node_castSucc,
      MultiOutputBranchingProgram.Nodes.eval_node_last_sink, List.append_nil]

private theorem fin2_eq_one_of_ne_zero {a : Fin 2} (ha : a ≠ 0) : a = 1 :=
  Fin.ext (by
    have := a.isLt
    have h0 : a.val ≠ 0 := fun h => ha (Fin.ext h)
    omega)

/-- Non-vacuous instantiation of `beame_uniqueIndicator_timeSpace_lower_bound` (`n = 2, R = 2`,
4 nodes, `T = 2`). -/
theorem witness_uniqueIndicator_bp :
    ∃ P : MultiOutputBranchingProgram (Fin 2) (Fin 2) Bool,
      P.size = 4 ∧ P.RunsInTime 2 ∧ (∀ x, P.eval x = uniqueIndicator x) ∧
      2 ^ 2 ≤ 64 * 2 * (Nat.clog 2 P.size + Nat.clog 2 3 + 3) := by
  let P := mkUniq2BoolBP
    (fun b => [decide (b ≠ 0), decide (b ≠ 0)])
    (fun b => [decide (b ≠ 1), decide (b ≠ 1)])
  have hT : P.RunsInTime 2 := mkUniq2BoolBP_runsInTime _ _
  have hcorr : ∀ x : Fin 2 → Fin 2, P.eval x = uniqueIndicator x := fun x => by
    rw [mkUniq2BoolBP_eval, uniqueIndicator_fin2]
    by_cases hx0 : x 0 = 0
    · simp only [hx0, ↓reduceIte, ne_eq, eq_comm]
    · simp only [hx0, ↓reduceIte]
      simp only [fin2_eq_one_of_ne_zero hx0, ne_eq, eq_comm]
  exact ⟨P, rfl, hT, hcorr, beame_uniqueIndicator_timeSpace_lower_bound le_rfl le_rfl P hT hcorr⟩

/-- Non-vacuous instantiation of `beame_bitStream_uniqueElements_timeSpace_lower_bound`
(`n = 2, R = 2, b = 1`, 4 nodes, `T = 2`). -/
theorem witness_bitStream_uniqueElements_bp :
    ∃ P : MultiOutputBranchingProgram (Fin 2) (Fin 2) Bool,
      P.size = 4 ∧ P.RunsInTime 2 ∧
      (∀ x, ∃ L : List (Fin 2), P.eval x = encodeValList 1 L ∧ ∀ v, v ∈ L ↔ IsUniqueVal x v) ∧
      2 ^ 2 ≤ 128 * 2 * (Nat.clog 2 P.size + Nat.clog 2 1 + 3) := by
  let P := mkUniq2BoolBP
    (fun b => if b = 0 then [] else [false, true])
    (fun b => if b = 1 then [] else [true, false])
  have hT : P.RunsInTime 2 := mkUniq2BoolBP_runsInTime _ _
  have hcorr : ∀ x : Fin 2 → Fin 2, ∃ L : List (Fin 2),
      P.eval x = encodeValList 1 L ∧ ∀ v, v ∈ L ↔ IsUniqueVal x v := fun x => by
    refine ⟨if x 0 = x 1 then [] else [x 0, x 1], ?_, fun v => by
        rw [isUniqueVal_fin2_iff]
        split_ifs with h <;> simp [h]⟩
    rw [mkUniq2BoolBP_eval]
    by_cases hx0 : x 0 = 0 <;> by_cases hx1 : x 1 = 0
    · simp [hx0, hx1]
    · simp [hx0, fin2_eq_one_of_ne_zero hx1]
    · simp [fin2_eq_one_of_ne_zero hx0, hx1]
    · simp [fin2_eq_one_of_ne_zero hx0, fin2_eq_one_of_ne_zero hx1]
  exact ⟨P, rfl, hT, hcorr,
    beame_bitStream_uniqueElements_timeSpace_lower_bound le_rfl le_rfl (by decide) P hT hcorr⟩

/-! ### Explicit 0-tape 3-step `MultiTapeTM` witnesses (`n = 2, R = 2, b = 1, s = 0, T = 3`) -/

private inductive Uniq2State where
  | read0 | seen (b : Bool) | emit (b : Bool)
  deriving DecidableEq, Fintype

/-- 0-tape `MultiTapeTM` outputting `uniqueIndicator x` on `encodeWordVec 1 x` in 3 steps
(`initCfg` begins at `inputPos = 1`). -/
private def uniq2IndTM : Turing.MultiTapeTM 0 Bool Uniq2State :=
  Turing.MultiTapeTM.ofTr .read0 fun st inp _ =>
    match st with
    | .read0 =>
      { inputTape := .pos, workTapes := Fin.elim0, output := none,
        state := some (.seen (inp.getD false)) }
    | .seen b0 =>
      let diff := b0 != inp.getD false
      { inputTape := .zero, workTapes := Fin.elim0, output := some diff,
        state := some (.emit diff) }
    | .emit b =>
      { inputTape := .zero, workTapes := Fin.elim0, output := some b, state := none }

/-- 0-tape `MultiTapeTM` outputting `encodeValList 1 (L x)` (arbitrary-order unique values) in
3 steps (`initCfg` begins at `inputPos = 1`). -/
private def uniq2ValTM : Turing.MultiTapeTM 0 Bool Uniq2State :=
  Turing.MultiTapeTM.ofTr .read0 fun st inp _ =>
    match st with
    | .read0 =>
      { inputTape := .pos, workTapes := Fin.elim0, output := none,
        state := some (.seen (inp.getD false)) }
    | .seen b0 =>
      let b1 := inp.getD false
      if b0 == b1 then
        { inputTape := .zero, workTapes := Fin.elim0, output := none, state := none }
      else
        { inputTape := .zero, workTapes := Fin.elim0, output := some b0,
          state := some (.emit b1) }
    | .emit b =>
      { inputTape := .zero, workTapes := Fin.elim0, output := some b, state := none }

private theorem encodeWordVec_one_fin2 (x : Fin 2 → Fin 2) :
    encodeWordVec 1 x = [(x 0).val.testBit 0, (x 1).val.testBit 0] := by
  simp only [encodeWordVec, List.ofFn_succ, List.ofFn_zero, List.flatMap_cons,
    List.flatMap_nil, List.cons_append, List.nil_append, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.val_zero]

private theorem uniq2TM_step1 (tm : Turing.MultiTapeTM 0 Bool Uniq2State) (x : Fin 2 → Fin 2)
    (hq0 : tm.q₀ = .read0)
    (htr : ∀ inp t, tm.tr .read0 inp t =
      { inputTape := .pos, workTapes := Fin.elim0, output := none,
        state := some (.seen (inp.getD false)) }) :
    let c1 := tm.runFrom (tm.initCfg (encodeWordVec 1 x)) 1
    c1.state = some (.seen ((x 0).val.testBit 0)) ∧
    c1.inputPos.val = 2 ∧
    c1.output = [] := by
  set w := encodeWordVec 1 x
  have hw_eq : w = [(x 0).val.testBit 0, (x 1).val.testBit 0] := encodeWordVec_one_fin2 x
  have hw_len : w.length = 2 := by
    rw [hw_eq]
    rfl
  let c0 := tm.initCfg w
  have hinp0 : c0.inputSymbol = some (w[0]'(by omega)) := Turing.inputSymbolInner 0 rfl (by omega)
  have hs1 : tm.runFrom c0 1 = tm.step c0 := rfl
  have hst0 : c0.state = some .read0 := congrArg some hq0
  dsimp only
  rw [hs1, Turing.MultiTapeTM.step_of_state hst0, htr, hinp0, Option.getD_some]
  refine ⟨?_, ?_, rfl⟩
  · simp only [Turing.Action.apply, hw_eq, List.getElem_cons_zero]
  · rw [Turing.Action.apply_inputPos]
    have hmv := Turing.val_moveInputPos_eq c0.inputPos .pos
    have hpos0 : c0.inputPos.val = 1 := rfl
    simp only [SignType.pos_eq_one, SignType.coe_one, hpos0, hw_len] at hmv
    have hmv2 : ((Turing.moveInputPos c0.inputPos .pos).val : ℤ) = 2 := by
      rw [SignType.pos_eq_one, hmv]
      norm_num
    exact_mod_cast hmv2

private theorem uniq2IndTM_runFrom_3 (x : Fin 2 → Fin 2) :
    (uniq2IndTM.runFrom (uniq2IndTM.initCfg (encodeWordVec 1 x)) 3).output =
      uniqueIndicator x := by
  set w := encodeWordVec 1 x
  have hw_eq : w = [(x 0).val.testBit 0, (x 1).val.testBit 0] := encodeWordVec_one_fin2 x
  have hw_len : w.length = 2 := by
    rw [hw_eq]
    rfl
  let c0 := uniq2IndTM.initCfg w
  obtain ⟨hst1, hpos1, hout1⟩ := uniq2TM_step1 uniq2IndTM x
    (by simp only [uniq2IndTM, Turing.MultiTapeTM.q₀_ofTr])
    (fun _ _ => by simp only [uniq2IndTM, Turing.MultiTapeTM.tr_ofTr])
  set c1 := uniq2IndTM.runFrom c0 1
  have hinp1 : c1.inputSymbol = some (w[1]'(by omega)) :=
    Turing.inputSymbolInner 1 (by omega) (by omega)
  have hc2 :
      (uniq2IndTM.runFrom c0 2).state =
        some (.emit (((x 0).val.testBit 0) != ((x 1).val.testBit 0))) ∧
      (uniq2IndTM.runFrom c0 2).output = [((x 0).val.testBit 0) != ((x 1).val.testBit 0)] := by
    have hs2 : uniq2IndTM.runFrom c0 2 = uniq2IndTM.step c1 := Function.iterate_succ_apply' _ 1 _
    rw [hs2, Turing.MultiTapeTM.step_of_state hst1]
    simp only [uniq2IndTM, Turing.MultiTapeTM.tr_ofTr, hinp1, Option.getD_some]
    refine ⟨?_, ?_⟩
    · simp only [Turing.Action.apply, hw_eq, List.getElem_cons_succ, List.getElem_cons_zero]
    · rw [Turing.Action.apply_output, hout1]
      simp only [hw_eq, List.getElem_cons_succ, List.getElem_cons_zero, List.nil_append,
        Option.toList_some]
  obtain ⟨hst2, hout2⟩ := hc2
  have hs3 : uniq2IndTM.runFrom c0 3 = uniq2IndTM.step (uniq2IndTM.runFrom c0 2) :=
    Function.iterate_succ_apply' _ 2 _
  rw [hs3, Turing.MultiTapeTM.step_of_state hst2, Turing.Action.apply_output, hout2]
  simp only [uniq2IndTM, Turing.MultiTapeTM.tr_ofTr, Option.toList_some, List.cons_append,
    List.nil_append, uniqueIndicator_fin2]
  by_cases hx0 : x 0 = 0 <;> by_cases hx1 : x 1 = 0
  · simp [hx0, hx1]
  · simp [hx0, fin2_eq_one_of_ne_zero hx1]
  · simp [fin2_eq_one_of_ne_zero hx0, hx1]
  · simp [fin2_eq_one_of_ne_zero hx0, fin2_eq_one_of_ne_zero hx1]

private theorem uniq2ValTM_runFrom_3 (x : Fin 2 → Fin 2) :
    (uniq2ValTM.runFrom (uniq2ValTM.initCfg (encodeWordVec 1 x)) 3).output =
      encodeValList 1 (if x 0 = x 1 then [] else [x 0, x 1]) := by
  set w := encodeWordVec 1 x
  have hw_eq : w = [(x 0).val.testBit 0, (x 1).val.testBit 0] := encodeWordVec_one_fin2 x
  have hw_len : w.length = 2 := by
    rw [hw_eq]
    rfl
  let c0 := uniq2ValTM.initCfg w
  obtain ⟨hst1, hpos1, hout1⟩ := uniq2TM_step1 uniq2ValTM x
    (by simp only [uniq2ValTM, Turing.MultiTapeTM.q₀_ofTr])
    (fun _ _ => by simp only [uniq2ValTM, Turing.MultiTapeTM.tr_ofTr])
  set c1 := uniq2ValTM.runFrom c0 1
  have hinp1 : c1.inputSymbol = some (w[1]'(by omega)) :=
    Turing.inputSymbolInner 1 (by omega) (by omega)
  have hs2 : uniq2ValTM.runFrom c0 2 = uniq2ValTM.step c1 := Function.iterate_succ_apply' _ 1 _
  have hs3 : uniq2ValTM.runFrom c0 3 = uniq2ValTM.step (uniq2ValTM.runFrom c0 2) :=
    Function.iterate_succ_apply' _ 2 _
  by_cases hx : x 0 = x 1
  · have hbeq : ((x 0).val.testBit 0 == (x 1).val.testBit 0) = true := by simp [hx]
    have hc2 :
        (uniq2ValTM.runFrom c0 2).state = none ∧ (uniq2ValTM.runFrom c0 2).output = [] := by
      rw [hs2, Turing.MultiTapeTM.step_of_state hst1]
      simp only [uniq2ValTM, Turing.MultiTapeTM.tr_ofTr, hinp1, Option.getD_some,
        hw_eq, List.getElem_cons_succ, List.getElem_cons_zero, hbeq, ↓reduceIte,
        Turing.Action.apply_output, hout1]
      exact ⟨rfl, rfl⟩
    rw [hs3, Turing.MultiTapeTM.step_of_halt hc2.1, hc2.2]
    simp only [hx, ↓reduceIte, encodeValList_nil]
  · have hbeq : ((x 0).val.testBit 0 == (x 1).val.testBit 0) = false := by
      by_cases hx0 : x 0 = 0 <;> by_cases hx1 : x 1 = 0
      · exact absurd (hx0.trans hx1.symm) hx
      · simp [hx0, fin2_eq_one_of_ne_zero hx1]
      · simp [fin2_eq_one_of_ne_zero hx0, hx1]
      · exact absurd ((fin2_eq_one_of_ne_zero hx0).trans (fin2_eq_one_of_ne_zero hx1).symm) hx
    have hc2 :
        (uniq2ValTM.runFrom c0 2).state = some (.emit ((x 1).val.testBit 0)) ∧
        (uniq2ValTM.runFrom c0 2).output = [(x 0).val.testBit 0] := by
      rw [hs2, Turing.MultiTapeTM.step_of_state hst1]
      simp only [uniq2ValTM, Turing.MultiTapeTM.tr_ofTr, hinp1, Option.getD_some,
        hw_eq, List.getElem_cons_succ, List.getElem_cons_zero, hbeq, Bool.false_eq_true, ↓reduceIte,
        Turing.Action.apply_output, hout1, List.nil_append, Option.toList_some, and_true]
      rfl
    obtain ⟨hst2, hout2⟩ := hc2
    rw [hs3, Turing.MultiTapeTM.step_of_state hst2, Turing.Action.apply_output, hout2]
    simp only [uniq2ValTM, Turing.MultiTapeTM.tr_ofTr, Option.toList_some, hx, ↓reduceIte,
      encodeValList_cons, encodeValList_nil, List.ofFn_succ, List.ofFn_zero, Fin.val_zero,
      List.cons_append, List.nil_append]

/-- Non-vacuous instantiations of `Turing.MultiTapeTM.beame_uniqueIndicator_timeSpace_lower_bound`
and `Turing.MultiTapeTM.beame_uniqueIndicator_linearSpace_lower_bound` on a 0-tape 3-step TM. -/
theorem witness_uniqueIndicator_tm :
    ∃ (State : Type) (_ : Fintype State) (tm : Turing.MultiTapeTM 0 Bool State),
      (∀ x : Fin 2 → Fin 2, tm.RunsInSpace (encodeWordVec 1 x) 0) ∧
      (∀ x : Fin 2 → Fin 2,
        (tm.runFrom (tm.initCfg (encodeWordVec 1 x)) 3).output = uniqueIndicator x) ∧
      2 ^ 2 ≤ 64 * 3 *
        (Nat.clog 2 ((3 + 1) * (2 * 1 + 2) *
          Fintype.card (Turing.BoundedStorage Bool State (fun _ : Fin 0 => 0)) * 3) +
          Nat.clog 2 3 + 3) ∧
      2 ^ 2 ≤ 64 * 3 *
        (Turing.storageBoundExp Bool 0 * 1 * 0 +
          Nat.clog 2 (Turing.storageBoundBase Bool State 0) +
          Nat.clog 2 4 + Nat.clog 2 4 + Nat.clog 2 3 + 5) := by
  have hspace : ∀ x : Fin 2 → Fin 2, uniq2IndTM.RunsInSpace (encodeWordVec 1 x) 0 :=
    fun _ => Turing.MultiTapeNTM.runsInSpace_zero_tapes _ _ _
  exact ⟨Uniq2State, inferInstance, uniq2IndTM, hspace, uniq2IndTM_runFrom_3,
    uniq2IndTM.beame_uniqueIndicator_timeSpace_lower_bound le_rfl le_rfl hspace
      uniq2IndTM_runFrom_3,
    uniq2IndTM.beame_uniqueIndicator_linearSpace_lower_bound le_rfl le_rfl hspace
      uniq2IndTM_runFrom_3⟩

/-- Non-vacuous instantiations of `Turing.MultiTapeTM.beame_uniqueElements_timeSpace_lower_bound`
and `Turing.MultiTapeTM.beame_uniqueElements_linearSpace_lower_bound` on a 0-tape 3-step TM. -/
theorem witness_uniqueElements_tm :
    ∃ (State : Type) (_ : Fintype State) (tm : Turing.MultiTapeTM 0 Bool State),
      (∀ x : Fin 2 → Fin 2, tm.RunsInSpace (encodeWordVec 1 x) 0) ∧
      (∀ x : Fin 2 → Fin 2, ∃ L : List (Fin 2),
        (tm.runFrom (tm.initCfg (encodeWordVec 1 x)) 3).output = encodeValList 1 L ∧
        ∀ v : Fin 2, v ∈ L ↔ IsUniqueVal x v) ∧
      2 ^ 2 ≤ 128 * 3 *
        (Nat.clog 2 ((3 + 1) * (2 * 1 + 2) *
          Fintype.card (Turing.BoundedStorage Bool State (fun _ : Fin 0 => 0)) * 3) +
          Nat.clog 2 1 + 3) ∧
      2 ^ 2 ≤ 128 * 3 *
        (Turing.storageBoundExp Bool 0 * 1 * 0 +
          Nat.clog 2 (Turing.storageBoundBase Bool State 0) +
          Nat.clog 2 4 + Nat.clog 2 4 + Nat.clog 2 1 + 5) := by
  have hspace : ∀ x : Fin 2 → Fin 2, uniq2ValTM.RunsInSpace (encodeWordVec 1 x) 0 :=
    fun _ => Turing.MultiTapeNTM.runsInSpace_zero_tapes _ _ _
  have hcorr : ∀ x : Fin 2 → Fin 2, ∃ L : List (Fin 2),
      (uniq2ValTM.runFrom (uniq2ValTM.initCfg (encodeWordVec 1 x)) 3).output = encodeValList 1 L ∧
      ∀ v : Fin 2, v ∈ L ↔ IsUniqueVal x v := fun x =>
    ⟨if x 0 = x 1 then [] else [x 0, x 1], uniq2ValTM_runFrom_3 x, fun v => by
      rw [isUniqueVal_fin2_iff]
      split_ifs with h <;> simp [h]⟩
  exact ⟨Uniq2State, inferInstance, uniq2ValTM, hspace, hcorr,
    uniq2ValTM.beame_uniqueElements_timeSpace_lower_bound le_rfl le_rfl (by decide)
      hspace hcorr,
    uniq2ValTM.beame_uniqueElements_linearSpace_lower_bound le_rfl le_rfl (by decide)
      hspace hcorr⟩

end CslibFrontierTests.BranchingProgramBeameUniqueElements
