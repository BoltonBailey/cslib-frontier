/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.BorodinCookSorting
public import CslibFrontier.Computability.BranchingProgram.MatrixMultiplicationTimeSpace.Encodings
import Mathlib.Tactic.Ring

/-!
# Schoolbook Streaming Upper Bound for Matrix Multiplication

Constructs `Cslib.BranchingPrograms.exists_schoolbook_matMul_program`: an explicit streaming
`MultiOutputBranchingProgram` computing `rowMajorList (A * B)` over any finite semiring `F`
in time `2 * n ^ 3` and DAG size `1 + n ^ 3 * (|F| + |F| ^ 2)`.
-/

public section

namespace Cslib.BranchingPrograms

open scoped BigOperators

private abbrev SchoolbookNode (n : ℕ) (F : Type*) :=
  Option (Fin (n * n) × Fin n × (F ⊕ (F × F)))

private def schoolbookNextIJ (m : ℕ) (F : Type*) [Semiring F] (ij : Fin ((m + 1) * (m + 1))) :
    SchoolbookNode (m + 1) F :=
  if h : ij.val + 1 < (m + 1) * (m + 1) then
    some (⟨ij.val + 1, h⟩, ⟨0, Nat.succ_pos m⟩, .inl 0)
  else none

private def schoolbookRowOf (m : ℕ) (ij : Fin ((m + 1) * (m + 1))) : Fin (m + 1) :=
  ⟨ij.val / (m + 1), Nat.div_lt_of_lt_mul ij.isLt⟩

private def schoolbookColOf (m : ℕ) (ij : Fin ((m + 1) * (m + 1))) : Fin (m + 1) :=
  ⟨ij.val % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩

private def schoolbookRank (m : ℕ) {F : Type*} : SchoolbookNode (m + 1) F → ℕ
  | none => 0
  | some (ij, k, .inl _) =>
    2 * (((m + 1) * (m + 1) - 1 - ij.val) * (m + 1) + (m - k.val)) + 2
  | some (ij, k, .inr _) =>
    2 * (((m + 1) * (m + 1) - 1 - ij.val) * (m + 1) + (m - k.val)) + 1

private theorem schoolbookRank_nextIJ_lt (m : ℕ) (F : Type*) [Semiring F]
    (ij : Fin ((m + 1) * (m + 1))) (k : Fin (m + 1)) (hk : ¬ (k.val + 1 < m + 1)) (p : F × F) :
    schoolbookRank m (schoolbookNextIJ m F ij) < schoolbookRank m (some (ij, k, .inr p)) := by
  dsimp only [schoolbookNextIJ]
  split_ifs with hnext
  · simp only [schoolbookRank]
    have hlt_ij := ij.isLt
    have hlt_k := k.isLt
    have hsub :
        (m + 1) * (m + 1) - 1 - ij.val = (m + 1) * (m + 1) - 1 - (ij.val + 1) + 1 := by omega
    have hstep_rk :
        ((m + 1) * (m + 1) - 1 - (ij.val + 1)) * (m + 1) + m <
          ((m + 1) * (m + 1) - 1 - ij.val) * (m + 1) :=
      calc ((m + 1) * (m + 1) - 1 - (ij.val + 1)) * (m + 1) + m
          < ((m + 1) * (m + 1) - 1 - (ij.val + 1)) * (m + 1) + (m + 1) := by omega
        _ = ((m + 1) * (m + 1) - 1 - (ij.val + 1) + 1) * (m + 1) := by ring
        _ = ((m + 1) * (m + 1) - 1 - ij.val) * (m + 1) := congrArg (· * (m + 1)) hsub.symm
    omega
  · simp only [schoolbookRank]
    omega

private def schoolbookGraph (m : ℕ) (F : Type*) [Semiring F] :
    MultiOutputBranchingProgram.Graph
      ((Fin (m + 1) × Fin (m + 1)) ⊕ (Fin (m + 1) × Fin (m + 1))) F F
      (SchoolbookNode (m + 1) F) where
  start := some (⟨0, Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m)⟩,
    ⟨0, Nat.succ_pos m⟩, .inl 0)
  node := fun
    | none => .sink []
    | some (ij, k, .inl acc) =>
      .branch (.inl (schoolbookRowOf m ij, k)) (fun _ => [])
        (fun a => some (ij, k, .inr (acc, a)))
    | some (ij, k, .inr (acc, a)) =>
      .branch (.inr (k, schoolbookColOf m ij))
        (fun b => if k.val + 1 < m + 1 then [] else [acc + a * b])
        (fun b => if hk : k.val + 1 < m + 1
          then some (ij, ⟨k.val + 1, hk⟩, .inl (acc + a * b))
          else schoolbookNextIJ m F ij)
  rank := schoolbookRank m
  rank_lt := fun v _ _ _ _ h => by
    cases v with
    | none => simp at h
    | some st =>
      rcases st with ⟨ij, k, ph⟩
      cases ph with
      | inl acc =>
        cases h
        dsimp only [schoolbookRank]
        omega
      | inr acca =>
        cases h
        by_cases hk : k.val + 1 < m + 1
        · simp only [hk, ↓reduceDIte, schoolbookRank]
          have := k.isLt
          omega
        · simp only [hk, ↓reduceDIte]
          exact schoolbookRank_nextIJ_lt m F ij k hk acca

private theorem evalNode_schoolbookGraph_inner (m : ℕ) {F : Type*} [Semiring F]
    (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) F) :
    ∀ (rem : ℕ) (ij : Fin ((m + 1) * (m + 1))) (k : Fin (m + 1)) (acc : F),
      (m + 1) - k.val = rem + 1 →
      (schoolbookGraph m F).evalNode (matPairInput A B) (some (ij, k, .inl acc)) =
        (acc + ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) => k.val ≤ r.val),
          A (schoolbookRowOf m ij) r * B r (schoolbookColOf m ij)) ::
          (schoolbookGraph m F).evalNode (matPairInput A B) (schoolbookNextIJ m F ij)
  | 0, ij, k, acc, hrem => by
    have hsing : Finset.univ.filter (fun r : Fin (m + 1) => k.val ≤ r.val) = {k} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      have := r.isLt
      omega
    rw [(schoolbookGraph m F).evalNode_branch _ rfl, List.nil_append,
      (schoolbookGraph m F).evalNode_branch _ rfl, hsing, Finset.sum_singleton]
    simp [show ¬ (k.val + 1 < m + 1) by omega]
  | rem + 1, ij, k, acc, hrem => by
    have hk_lt : k.val + 1 < m + 1 := by omega
    have hins : Finset.univ.filter (fun r : Fin (m + 1) => k.val ≤ r.val) =
        insert k (Finset.univ.filter fun r : Fin (m + 1) => k.val + 1 ≤ r.val) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [(schoolbookGraph m F).evalNode_branch _ rfl, List.nil_append,
      (schoolbookGraph m F).evalNode_branch _ rfl]
    simp only [hk_lt, ↓reduceIte, ↓reduceDIte, List.nil_append, matPairInput_inl, matPairInput_inr]
    rw [evalNode_schoolbookGraph_inner m A B rem ij ⟨k.val + 1, hk_lt⟩
      (acc + A (schoolbookRowOf m ij) k * B k (schoolbookColOf m ij)) (by
        dsimp only
        omega)]
    congr 1
    rw [hins, Finset.sum_insert (by simp), add_assoc]

private theorem evalNode_schoolbookGraph_outer (m : ℕ) {F : Type*} [Semiring F]
    (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) F) :
    ∀ (rem : ℕ) (ij : Fin ((m + 1) * (m + 1))), (m + 1) * (m + 1) - ij.val = rem + 1 →
      (schoolbookGraph m F).evalNode (matPairInput A B)
        (some (ij, ⟨0, Nat.succ_pos m⟩, .inl 0)) =
        (rowMajorList (A * B)).drop ij.val
  | 0, ij, hrem => by
    rw [evalNode_schoolbookGraph_inner m A B m ij ⟨0, Nat.succ_pos m⟩ 0 (by simp),
      show schoolbookNextIJ m F ij = none by
        simp [schoolbookNextIJ, show ¬ ij.val + 1 < (m + 1) * (m + 1) by omega],
      (schoolbookGraph m F).evalNode_sink _ rfl,
      List.drop_eq_getElem_cons (i := ij.val) (by
        rw [length_rowMajorList]
        exact ij.isLt),
      List.drop_eq_nil_of_le (by
        rw [length_rowMajorList]
        omega)]
    simp [getElem_rowMajorList, Matrix.mul_apply, schoolbookRowOf, schoolbookColOf]
  | rem + 1, ij, hrem => by
    have hlt : ij.val + 1 < (m + 1) * (m + 1) := by omega
    rw [evalNode_schoolbookGraph_inner m A B m ij ⟨0, Nat.succ_pos m⟩ 0 (by simp),
      show schoolbookNextIJ m F ij = some (⟨ij.val + 1, hlt⟩, ⟨0, Nat.succ_pos m⟩, .inl 0) by
        simp [schoolbookNextIJ, hlt],
      evalNode_schoolbookGraph_outer m A B rem ⟨ij.val + 1, hlt⟩ (by
        dsimp only
        omega),
      List.drop_eq_getElem_cons (i := ij.val) (by
        rw [length_rowMajorList]
        exact ij.isLt)]
    simp [getElem_rowMajorList, Matrix.mul_apply, schoolbookRowOf, schoolbookColOf]

/-- Exact schoolbook streaming `MultiOutputBranchingProgram` for `n × n` matrix multiplication over
any finite semiring `F` (`q := Fintype.card F`): for `n ≥ 1`, runs in time `2 * n ^ 3` with DAG
size `1 + n ^ 3 * (q + q ^ 2)` (so `Nat.clog q P.size = O(log_q n)`) and outputs
`rowMajorList (A * B)` (and for `n = 0`, `P.size = 1` and `T = 0`). -/
theorem exists_schoolbook_matMul_program (n : ℕ) (F : Type*) [Semiring F] [Fintype F] :
    ∃ P : MultiOutputBranchingProgram ((Fin n × Fin n) ⊕ (Fin n × Fin n)) F F,
      P.size = 1 + n ^ 3 * (Fintype.card F + Fintype.card F ^ 2) ∧
      P.RunsInTime (2 * n ^ 3) ∧
      ∀ A B : Matrix (Fin n) (Fin n) F,
        P.eval (matPairInput A B) = rowMajorList (A * B) := by
  cases n with
  | zero =>
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    refine ⟨⟨.node .empty (.sink []), 0⟩, by simp, fun _ => by
      simp only [MultiOutputBranchingProgram.evalTime]
      rw [h0, MultiOutputBranchingProgram.Nodes.evalTime_node_last_sink]
      exact Nat.zero_le _,
      fun _ _ => by
        simp only [MultiOutputBranchingProgram.eval, rowMajorList_eq, List.finRange_zero,
          List.flatMap_nil]
        rw [h0, MultiOutputBranchingProgram.Nodes.eval_node_last_sink]⟩
  | succ m =>
    obtain ⟨P, hsize, heval, htime⟩ := (schoolbookGraph m F).exists_program_runsInTime
    have hpos : 1 ≤ (m + 1) * (m + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m)
    have hcard :
        Fintype.card (SchoolbookNode (m + 1) F) =
          1 + (m + 1) ^ 3 * (Fintype.card F + Fintype.card F ^ 2) := by
      simp only [SchoolbookNode, Fintype.card_option, Fintype.card_prod, Fintype.card_sum,
        Fintype.card_fin]
      ring
    have hrk0 : (schoolbookGraph m F).rank (schoolbookGraph m F).start = 2 * (m + 1) ^ 3 := by
      dsimp only [schoolbookGraph, schoolbookRank]
      have h2 : ((m + 1) * (m + 1) - 1) * (m + 1) + m + 1 = (m + 1) ^ 3 := by
        zify [hpos]
        ring
      simp only [Nat.sub_zero]
      omega
    refine ⟨P, hsize.trans hcard, hrk0 ▸ htime, fun A B => ?_⟩
    rw [heval]
    simpa [schoolbookGraph] using
      evalNode_schoolbookGraph_outer m A B ((m + 1) * (m + 1) - 1) ⟨0, hpos⟩ (by
        dsimp only
        omega)

end Cslib.BranchingPrograms
