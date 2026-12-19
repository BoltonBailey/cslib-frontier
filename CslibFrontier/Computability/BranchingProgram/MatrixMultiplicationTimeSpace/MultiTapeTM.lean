/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Machines.Turing.MultiTape.ConfigBound
public import CslibFrontier.Computability.BranchingProgram.MatrixMultiplicationTimeSpace.Encodings
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.BranchingProgram.MatrixMultiplicationTimeSpace.Ordered
import CslibFrontier.Foundations.Data.BitString.ZModTwo
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Native `Turing.MultiTapeTM` Time–Space Lower Bounds for `ZMod 2` Matrix Multiplication

Lowers `Cslib.BranchingPrograms.matMul_ordered_timeSpace_lower_bound` through
`Turing.MultiTapeTM.exists_multiOutputBranchingProgram_runsInTime` ([BorodinCook1982]) to yield
native binary `MultiTapeTM` write-only `ZMod 2` lower bounds (`C = 144`):
`Turing.MultiTapeTM.matMul_timeSpace_lower_bound` and
`Turing.MultiTapeTM.matMul_linearSpace_lower_bound`.
-/

public section

namespace Turing.MultiTapeTM

open Cslib.BranchingPrograms

private def reindexNodes {ι ι' α α' Out Out' : Type*}
    (eI : ι' ≃ ι) (eA : α' ≃ α) (fO : Out → Out') :
    {s : ℕ} → MultiOutputBranchingProgram.Nodes ι α Out s →
      MultiOutputBranchingProgram.Nodes ι' α' Out' s
  | _, .empty => .empty
  | _, .node Q (.sink out) => .node (reindexNodes eI eA fO Q) (.sink (out.map fO))
  | _, .node Q (.branch i em next) =>
    .node (reindexNodes eI eA fO Q)
      (.branch (eI.symm i) (fun a' => (em (eA a')).map fO) (fun a' => next (eA a')))

private theorem eval_and_evalTime_reindexNodes {ι ι' α α' Out Out' : Type*}
    (eI : ι' ≃ ι) (eA : α' ≃ α) (fO : Out → Out') (x' : ι' → α') :
    ∀ {s : ℕ} (Q : MultiOutputBranchingProgram.Nodes ι α Out s) (v : Fin s),
      (reindexNodes eI eA fO Q).eval x' v =
        (Q.eval (fun i => eA (x' (eI.symm i))) v).map fO ∧
      (reindexNodes eI eA fO Q).evalTime x' v =
        Q.evalTime (fun i => eA (x' (eI.symm i))) v
  | _, .empty, v => v.elim0
  | _, .node Q (.sink _), v => by
    cases v using Fin.lastCases with
    | last =>
      simp [reindexNodes, MultiOutputBranchingProgram.Nodes.eval_node_last_sink,
        MultiOutputBranchingProgram.Nodes.evalTime_node_last_sink]
    | cast u =>
      simp only [reindexNodes, MultiOutputBranchingProgram.Nodes.eval_node_castSucc,
        MultiOutputBranchingProgram.Nodes.evalTime_node_castSucc]
      exact eval_and_evalTime_reindexNodes eI eA fO x' Q u
  | _, .node Q (.branch _ _ _), v => by
    cases v using Fin.lastCases with
    | last =>
      simp [reindexNodes, MultiOutputBranchingProgram.Nodes.eval_node_last_branch,
        MultiOutputBranchingProgram.Nodes.evalTime_node_last_branch, List.map_append,
        eval_and_evalTime_reindexNodes eI eA fO x' Q]
    | cast u =>
      simp only [reindexNodes, MultiOutputBranchingProgram.Nodes.eval_node_castSucc,
        MultiOutputBranchingProgram.Nodes.evalTime_node_castSucc]
      exact eval_and_evalTime_reindexNodes eI eA fO x' Q u

private def matPairIndexEquiv (n : ℕ) :
    ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ≃ Fin (2 * n * n) :=
  (finProdFinEquiv.sumCongr finProdFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (by ring)))

private theorem encodeWordVec_matPairInput {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    encodeWordVec 1
        (fun i => (ZMod.finEquiv 2).symm.toEquiv
          (matPairInput A B ((matPairIndexEquiv n).symm i))) =
      encodeMatPair A B := by
  refine List.ext_getElem ?_ fun idx hidx hidxR => ?_
  · rw [length_encodeWordVec, encodeMatPair_eq, List.length_append, length_encodeMatBits,
      length_encodeMatBits]
    ring
  · have hlt : idx < 2 * n * n * 1 := by
      rw [length_encodeWordVec] at hidx
      exact hidx
    rw [getElem_encodeWordVec (le_refl 1) _ idx hlt]
    have htest (a : ZMod 2) :
        ((ZMod.finEquiv 2).symm.toEquiv a).val.testBit 0 = decide (a = 1) := by
      fin_cases a <;> decide
    simp only [Nat.div_one, Nat.mod_one, htest, encodeMatPair_eq]
    by_cases hleft : idx < n * n
    · rw [List.getElem_append_left (by
        rw [length_encodeMatBits]
        exact hleft)]
      have hsymm : (matPairIndexEquiv n).symm ⟨idx, by simpa only [mul_one] using hlt⟩ =
          .inl (finProdFinEquiv.symm ⟨idx, hleft⟩) :=
        (Equiv.symm_apply_eq _).mpr (Fin.ext (by simp [matPairIndexEquiv, Nat.mod_add_div]))
      simp [encodeMatBits_eq, getElem_rowMajorList A idx hleft, hsymm,
        finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat]
    · rw [List.getElem_append_right (by
        rw [length_encodeMatBits]
        omega)]
      simp only [length_encodeMatBits]
      have h2nn : idx < n * n + n * n := by
        convert hlt using 1
        ring
      have hsub : idx - n * n < n * n := by omega
      have hsymm : (matPairIndexEquiv n).symm ⟨idx, by simpa only [mul_one] using hlt⟩ =
          .inr (finProdFinEquiv.symm ⟨idx - n * n, hsub⟩) :=
        (Equiv.symm_apply_eq _).mpr (Fin.ext (by
          simp [matPairIndexEquiv, Nat.mod_add_div,
            Nat.sub_add_cancel (Nat.le_of_not_lt hleft)]))
      simp [encodeMatBits_eq, getElem_rowMajorList B (idx - n * n) hsub, hsymm,
        finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat]

/-- **Native `Turing.MultiTapeTM` write-only `ZMod 2` matrix-multiplication time–space lower
bound (`C = 144`)**, lowering directly through
`Turing.MultiTapeTM.exists_multiOutputBranchingProgram_runsInTime` ([Grigoriev1976], [Yesha1984],
[Abrahamson1991], [BorodinCook1982]): for any `k`-tape `MultiTapeTM` computing
`encodeMatBits (A * B)` from `encodeMatPair A B` on all `n × n` `ZMod 2` matrices in `T` steps and
visited work-tape space `s`,
`n ^ 3 ≤ 144 * T * Nat.clog 2 ((T + 1) * (2 * n * n + 2) * |BoundedStorage Bool State s| * 3)`. -/
theorem matMul_timeSpace_lower_bound {k n s T : ℕ} {State : Type*} [Fintype State]
    (tm : MultiTapeTM k Bool State)
    (hspace : ∀ A B : Matrix (Fin n) (Fin n) (ZMod 2),
      tm.RunsInSpace (encodeMatPair A B) s)
    (hspec : ∀ A B : Matrix (Fin n) (Fin n) (ZMod 2),
      (tm.runFrom (tm.initCfg (encodeMatPair A B)) T).output = encodeMatBits (A * B)) :
    n ^ 3 ≤ 144 * T *
      Nat.clog 2 ((T + 1) * (2 * n * n + 2) *
        Fintype.card (BoundedStorage Bool State (fun _ : Fin k => s)) * 3) := by
  cases n with
  | zero => simp
  | succ m =>
    set n := m + 1
    obtain ⟨P, hsize, hT, heval⟩ :=
      tm.exists_multiOutputBranchingProgram_runsInTime (n := 2 * n * n) (R := 2) (b := 1)
        (by positivity) le_rfl s T
    let eI := matPairIndexEquiv n
    let eA : ZMod 2 ≃ Fin 2 := (ZMod.finEquiv 2).symm.toEquiv
    let fO : Bool → ZMod 2 := Cslib.BitString.bitEquiv.symm
    let P' : MultiOutputBranchingProgram
        ((Fin n × Fin n) ⊕ (Fin n × Fin n)) (ZMod 2) (ZMod 2) :=
      ⟨reindexNodes eI eA fO P.nodes, P.start⟩
    have hP'_time : P'.RunsInTime T := fun x' => by
      dsimp only [P', MultiOutputBranchingProgram.evalTime]
      rw [(eval_and_evalTime_reindexNodes eI eA fO x' P.nodes P.start).2]
      exact hT _
    have hP'_spec (A B : Matrix (Fin n) (Fin n) (ZMod 2)) :
        P'.eval (matPairInput A B) = rowMajorList (A * B) := by
      dsimp only [P', MultiOutputBranchingProgram.eval]
      rw [(eval_and_evalTime_reindexNodes eI eA fO _ P.nodes P.start).1]
      have hrun := heval (fun i => eA (matPairInput A B (eI.symm i)))
        (by
          rw [encodeWordVec_matPairInput]
          exact hspace A B)
      rw [encodeWordVec_matPairInput, hspec A B] at hrun
      change List.map fO (P.eval fun i => eA (matPairInput A B (eI.symm i))) = rowMajorList (A * B)
      rw [hrun, encodeMatBits_eq, List.map_map]
      have hcomp : fO ∘ (fun c : ZMod 2 => decide (c = 1)) = id := by
        funext c
        fin_cases c <;> decide
      rw [hcomp, List.map_id]
    have hlb := matMul_ordered_timeSpace_lower_bound P' hP'_time hP'_spec
    rw [ZMod.card 2] at hlb
    simpa [P', hsize, mul_one] using hlb

/-- **Linear-space-parameter form of the native `MultiTapeTM` `ZMod 2` matrix-multiplication
lower bound** ([Grigoriev1976], [Yesha1984], [Abrahamson1991], [BorodinCook1982]): for any `k`-tape
`State`-state `MultiTapeTM` computing `encodeMatBits (A * B)` from `encodeMatPair A B` on all
`n × n` `ZMod 2` matrices within `T` steps and visited work-tape space `s`, eliminates
`|BoundedStorage|` explicitly in terms of `s`, yielding
`n ^ 3 ≤ 144 * T * (storageBoundExp Bool k * (k + 1) * s +`
`Nat.clog 2 (storageBoundBase Bool State k) + Nat.clog 2 (T + 1) +`
`Nat.clog 2 (2 * n * n + 2) + 2)`. -/
theorem matMul_linearSpace_lower_bound {k n s T : ℕ} {State : Type*} [Fintype State]
    (tm : MultiTapeTM k Bool State)
    (hspace : ∀ A B : Matrix (Fin n) (Fin n) (ZMod 2),
      tm.RunsInSpace (encodeMatPair A B) s)
    (hspec : ∀ A B : Matrix (Fin n) (Fin n) (ZMod 2),
      (tm.runFrom (tm.initCfg (encodeMatPair A B)) T).output = encodeMatBits (A * B)) :
    n ^ 3 ≤ 144 * T *
      (storageBoundExp Bool k * (k + 1) * s +
        Nat.clog 2 (storageBoundBase Bool State k) +
        Nat.clog 2 (T + 1) + Nat.clog 2 (2 * n * n + 2) + 2) :=
  (matMul_timeSpace_lower_bound tm hspace hspec).trans
    (Nat.mul_le_mul_left _ (clog_boundedStorage_config_card_le (k := k) (m := 2 * n * n)
      (s := s) (T := T) (State := State)))

end Turing.MultiTapeTM
