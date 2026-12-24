/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.SparseDescriptorRealization
import Mathlib.Data.List.GetD
import CslibFrontier.Foundations.LinearAlgebra.Matrix.IndexOnePencil

/-!
# Every rational pencil of index at most one has an accepted decoupling

`Cslib.LinearAlgebra.SparseDecouplingCert` certifies that a rational descriptor system
`E ż = F z + G u` has index at most one, and `Cslib.LinearAlgebra.SparseRealizationCert` certifies
the input maps of its reduced system. Here it is shown that both certificates always exist. The
index condition is stated for the pencil itself: a vector `ζ` with `E ζ = 0` whose image `F ζ` lies
in the range of `E` is `0`.

## The argument

Let `b₁, …, b_k` be a basis of `{ζ | F ζ ∈ range E}`, and `c₁, …, c_r` a basis of `ker E`. The
index condition says that the vectors `E bᵢ` and `F cⱼ` are linearly independent, so they are a
basis. With the `bᵢ` and `cⱼ` as columns of `U`, and with `T` the inverse of the matrix with the
columns `E bᵢ` and `F cⱼ`,

  `T E U = [[1, 0], [0, 0]]`,  `T F U = [[A, 0], [0, 1]]`,

which is the form that the checker asks for, with identity matrices as triangular factors.

The checker compares sparse rows entry by entry, and also reads columns outside the declared size,
so the sparse rows here are chosen without entries outside it.

## Main results

* `Cslib.LinearAlgebra.SparseDecouplingCert.exists_check`: a decoupling certificate is accepted for
  every pencil of index at most one.
* `Cslib.LinearAlgebra.SparseRealizationCert.exists_check`: every accepted decoupling has accepted
  input maps.
-/

public section

open Matrix Mathlib.Tactic.Matrix

namespace Cslib.LinearAlgebra

/-! ### Comparison of sparse rows -/

private theorem pairwise_insertAdd (e : ℕ × ℚ) {r : List (ℕ × ℚ)}
    (h : r.Pairwise fun x y => x.1 < y.1) : (insertAdd e r).Pairwise (fun x y => x.1 < y.1) ∧
      ∀ y ∈ insertAdd e r, y.1 = e.1 ∨ ∃ x ∈ r, y.1 = x.1 := by
  induction r with
  | nil => simp [insertAdd]
  | cons x r ih =>
    rw [List.pairwise_cons] at h
    obtain ⟨ih₁, ih₂⟩ := ih h.2
    simp only [insertAdd, cond_eq_ite, Nat.blt_eq, Nat.beq_eq]
    split_ifs with h₁ h₂
    · refine ⟨List.pairwise_cons.2 ⟨fun y hy => ?_, List.pairwise_cons.2 h⟩, by aesop⟩
      rcases List.mem_cons.1 hy with rfl | hy
      exacts [h₁, h₁.trans (h.1 y hy)]
    · exact ⟨List.pairwise_cons.2 h, by aesop⟩
    · refine ⟨List.pairwise_cons.2 ⟨fun y hy => ?_, ih₁⟩, fun y hy => ?_⟩
      swap
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact .inr ⟨y, List.mem_cons_self, rfl⟩
        · exact (ih₂ y hy).imp_right fun ⟨z, hz, h'⟩ => ⟨z, List.mem_cons_of_mem _ hz, h'⟩
      rcases ih₂ y hy with h' | ⟨z, hz, h'⟩
      exacts [by omega, h' ▸ h.1 z hz]

private theorem pairwise_sparseNormalize (r : List (ℕ × ℚ)) :
    (sparseNormalize r).Pairwise fun x y => x.1 < y.1 := by
  induction r with
  | nil => exact .nil
  | cons e r ih => exact (pairwise_insertAdd e ih).1

private theorem sparseGet_of_mem {r : List (ℕ × ℚ)} (h : r.Pairwise fun x y => x.1 < y.1)
    {e : ℕ × ℚ} (he : e ∈ r) : sparseGet r e.1 = e.2 := by
  induction r with
  | nil => simp at he
  | cons x r ih =>
    rw [List.pairwise_cons] at h
    rw [sparseGet_cons]
    rcases List.mem_cons.1 he with rfl | he
    · rw [ite_eq_left rfl, sparseGet_eq_zero fun y hy hxy => absurd hxy (h.1 y hy).ne', add_zero]
    · rw [ite_eq_right (h.1 e he).ne, ih h.2 he]

/-- The sparse rows have no values in the columns from `n` on. -/
private def ColsLt (n : ℕ) (rows : List (List (ℕ × ℚ))) : Prop :=
  ∀ i j, n ≤ j → sparseGet (rows.getD i []) j = 0

private theorem exists_colsLt (rows : List (List (ℕ × ℚ))) : ∃ n, ColsLt n rows := by
  refine ⟨(rows.flatten.map (·.1)).sum + 1, fun i j hj => sparseGet_eq_zero fun e he h => ?_⟩
  have hmem : e ∈ rows.flatten := by
    rw [List.getD_eq_getElem?_getD] at he
    rcases hi : rows[i]? with _ | r
    · simp [hi] at he
    · rw [hi, Option.getD_some] at he
      exact List.mem_flatten.2 ⟨r, List.mem_of_getElem? hi, he⟩
  have := List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := (·.1)) hmem)
  omega

/-- **Equal matrices pass the comparison** `eqSparse`, if the rows and the columns of both sides lie
in the size of the matrix. -/
private theorem eqSparse_of_ofSparse_eq {m n : ℕ} {X Y : List (List (ℕ × ℚ))} (hX : X.length ≤ m)
    (hY : Y.length ≤ m) (hX' : ColsLt n X) (hY' : ColsLt n Y)
    (h : ofSparse m n X = ofSparse m n Y) : eqSparse X Y = true := by
  have hget : ∀ i j, sparseGet ((subSparse X Y).getD i []) j = 0 := fun i j => by
    have := congrFun (congrFun (ofSparse_subSparse (i + 1) (j + 1) X Y) (Fin.last i)) (Fin.last j)
    simp only [ofSparse_apply, Matrix.sub_apply, Fin.val_last] at this
    rw [this, sub_eq_zero]
    rcases Nat.lt_or_ge i m with hi | hi
    · rcases Nat.lt_or_ge j n with hj | hj
      · exact congrFun (congrFun h ⟨i, hi⟩) ⟨j, hj⟩
      · rw [hX' i j hj, hY' i j hj]
    · rw [List.getD_eq_default _ _ (hX.trans hi), List.getD_eq_default _ _ (hY.trans hi)]
  simp only [eqSparse, isZeroSparse, List.all_eq_true, beq_iff_eq]
  intro r hr e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  rw [← sparseGet_of_mem (pairwise_sparseNormalize _) he, sparseGet_sparseNormalize]
  simpa [List.getD_eq_getElem?_getD, hi] using hget i e.1

private theorem isZeroSparse_of_ofSparse_eq {m n : ℕ} {X : List (List (ℕ × ℚ))}
    (hX : X.length ≤ m) (hX' : ColsLt n X) (h : ofSparse m n X = 0) : isZeroSparse X = true := by
  have := eqSparse_of_ofSparse_eq (Y := []) hX (Nat.zero_le m) hX' (fun _ _ _ => by simp)
    (h.trans (by ext; simp [ofSparse_apply]))
  cases X <;> simpa [eqSparse, subSparse] using this

private theorem ColsLt.sparseMul {n : ℕ} {C : List (List (ℕ × ℚ))} (hC : ColsLt n C)
    (B : List (List (ℕ × ℚ))) : ColsLt n (sparseMul B C) := fun i j hj => by
  have := congrFun (congrFun (ofSparse_sparseMul (l := i + 1) (n := j + 1) B C le_rfl)
    (Fin.last i)) (Fin.last j)
  simp only [ofSparse_apply, Matrix.mul_apply, Fin.val_last, hC _ j hj, mul_zero,
    Finset.sum_const_zero] at this
  exact this

private theorem ColsLt.subSparse {n : ℕ} {X Y : List (List (ℕ × ℚ))} (hX : ColsLt n X)
    (hY : ColsLt n Y) : ColsLt n (subSparse X Y) := fun i j hj => by
  have := congrFun (congrFun (ofSparse_subSparse (i + 1) (j + 1) X Y) (Fin.last i)) (Fin.last j)
  simpa only [ofSparse_apply, Matrix.sub_apply, Fin.val_last, hX i j hj, hY i j hj,
    sub_zero] using this

private theorem colsLt_map_loCols (k : ℕ) (X : List (List (ℕ × ℚ))) :
    ColsLt k (X.map (loCols k)) := fun i j hj => by
  rw [getD_map_nil _ rfl]
  refine sparseGet_eq_zero fun e he h => ?_
  simp only [loCols, List.mem_filter, Nat.blt_eq] at he
  omega

private theorem ColsLt.map_hiCols {n k r : ℕ} {X : List (List (ℕ × ℚ))} (hX : ColsLt n X)
    (h : n ≤ k + r) : ColsLt r (X.map (hiCols k)) := fun i j hj => by
  rw [getD_map_nil _ rfl, sparseGet_hiCols]
  exact hX i _ (by omega)

private theorem ColsLt.take {n : ℕ} {X : List (List (ℕ × ℚ))} (hX : ColsLt n X) (k : ℕ) :
    ColsLt n (X.take k) := fun i j hj => by
  rcases Nat.lt_or_ge i k with hi | hi
  · simpa [List.getD_eq_getElem?_getD, hi] using hX i j hj
  · simp [List.getD_eq_getElem?_getD, Nat.not_lt.2 hi]

private theorem ColsLt.drop {n : ℕ} {X : List (List (ℕ × ℚ))} (hX : ColsLt n X) (k : ℕ) :
    ColsLt n (X.drop k) := fun i j hj => by
  simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using hX (k + i) j hj

private theorem colsLt_oneSparse (n : ℕ) : ColsLt n (oneSparse n) := fun i j hj => by
  rcases Nat.lt_or_ge i n with hi | hi
  · simp [oneSparse, List.getD_eq_getElem?_getD, hi, sparseGet_cons, (hi.trans_le hj).ne]
  · simp [oneSparse, List.getD_eq_getElem?_getD, Nat.not_lt.2 hi]

private theorem colsLt_sparseOfRows {m n : ℕ} {rows : List (List ℚ)}
    (h : isShape m n rows = true) : ColsLt n (sparseOfRows rows) := fun i j hj => by
  have := congrFun (congrFun (ofSparse_sparseOfRows (i + 1) (j + 1) rows) (Fin.last i))
    (Fin.last j)
  simp only [ofSparse_apply, Fin.val_last, ofLists_apply, ofList_apply] at this
  rw [this]
  simp only [isShape, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  refine List.getD_eq_default _ _ ?_
  rcases Nat.lt_or_ge i rows.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi, h.2 _ (List.getElem_mem hi)]
    exact hj
  · rw [List.getD_eq_default _ _ hi]
    exact Nat.zero_le j

/-- Every rational matrix has sparse rows of its size. -/
private theorem exists_sparse {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) :
    ∃ X : List (List (ℕ × ℚ)), X.length = m ∧ ColsLt n X ∧ ofSparse m n X = M := by
  obtain ⟨rows, h, rfl⟩ := exists_isShape_ofLists_eq M
  refine ⟨sparseOfRows rows, ?_, colsLt_sparseOfRows h, ofSparse_sparseOfRows _ _ _⟩
  rw [length_sparseOfRows]
  simp only [isShape, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

private theorem isTriangular_oneSparse (lower : Bool) (n : ℕ) :
    isTriangular lower n (oneSparse n) = true := by
  have key : ∀ n i, triGo lower i (List.ofFn fun p : Fin n => [(i + (p : ℕ), (1 : ℚ))]) = true := by
    intro n
    induction n with
    | zero => simp [triGo]
    | succ n ih =>
      intro i
      have := ih (i + 1)
      simp only [Nat.add_right_comm i 1] at this
      simp only [List.ofFn_succ, triGo, Fin.val_zero, add_zero, Fin.val_succ, ← add_assoc, this]
      cases lower <;> simp [sparseGet_cons]
  simpa [isTriangular, oneSparse] using key n 0

private theorem eqSparse_oneSparse {n : ℕ} {X Y : List (List (ℕ × ℚ))} (hX : X.length ≤ n)
    (hY : Y.length ≤ n) (hc : ColsLt n Y) (h : ofSparse n n X * ofSparse n n Y = 1) :
    eqSparse (sparseMul X Y) (oneSparse n) = true :=
  eqSparse_of_ofSparse_eq ((length_sparseMul _ _).trans_le hX) (by simp [oneSparse])
    (hc.sparseMul _) (colsLt_oneSparse n) (by
      rw [ofSparse_sparseMul _ _ hY, h, ofSparse_oneSparse])

private theorem isLUOf_oneSparse {n : ℕ} {X : List (List (ℕ × ℚ))} (hl : X.length ≤ n)
    (hc : ColsLt n X) (hX : ofSparse n n X = 1) :
    isLUOf n (oneSparse n) (oneSparse n) X = true := by
  have h1 : (oneSparse n).length = n := by simp [oneSparse]
  simp only [isLUOf, isTriangular_oneSparse, Bool.true_and]
  refine eqSparse_of_ofSparse_eq (by rw [length_sparseMul, h1]) hl
    ((colsLt_oneSparse n).sparseMul _) hc ?_
  rw [ofSparse_sparseMul _ _ h1.le, ofSparse_oneSparse, Matrix.one_mul, hX]

/-! ### Existence of certificates -/

section Exists

variable {N : ℕ} {E F G : List (List (ℕ × ℚ))}

/-- **Every rational pencil of index at most one has an accepted decoupling.** The index condition
`h`: a vector of the kernel of `E` whose image under `F` lies in the range of `E` is `0`. -/
theorem SparseDecouplingCert.exists_check (hE : E.length ≤ N) (hF : F.length ≤ N)
    (h : ∀ ζ η, ofSparse N N E *ᵥ ζ = 0 → ofSparse N N F *ᵥ ζ = ofSparse N N E *ᵥ η → ζ = 0) :
    ∃ d : SparseDecouplingCert, d.check N E F = true := by
  obtain ⟨k, r, T, T', U, U', A, hN, hT, -, hU, -, hTEU, hTFU⟩ :=
    Cslib.ForMathlib.Matrix.exists_index_one_normalForm h
  rw [Fintype.card_fin] at hN
  set σ := blockEquiv hN
  obtain ⟨sT, lT, cT, mT⟩ := exists_sparse (T.submatrix σ id)
  obtain ⟨sT', lT', cT', mT'⟩ := exists_sparse (T'.submatrix id σ)
  obtain ⟨sU, lU, cU, mU⟩ := exists_sparse (U.submatrix id σ)
  obtain ⟨sU', lU', cU', mU'⟩ := exists_sparse (U'.submatrix σ id)
  obtain ⟨sK, lK, cK, mK⟩ := exists_sparse (0 : Matrix (Fin r) (Fin k) ℚ)
  obtain ⟨rA, hA, mA⟩ := exists_isShape_ofLists_eq A
  have hbar : ∀ X : List (List (ℕ × ℚ)), X.length ≤ N →
      fromBlocks (ofSparse k k (blk₁₁ k (sparseMul (sparseMul sT X) sU)))
        (ofSparse k r (blk₁₂ k (sparseMul (sparseMul sT X) sU)))
        (ofSparse r k (blk₂₁ k (sparseMul (sparseMul sT X) sU)))
        (ofSparse r r (blk₂₂ k (sparseMul (sparseMul sT X) sU))) =
      T * ofSparse N N X * U := fun X hX => by
    rw [← ofSparse_submatrix_blockEquiv hN, ofSparse_sparseMul _ _ lU.le,
      ofSparse_sparseMul _ _ hX, mT, mU]
    ext i j
    simp [Matrix.mul_apply, σ]
  obtain ⟨hE₁₁, hE₁₂, hE₂₁, hE₂₂⟩ := fromBlocks_inj.1 ((hbar E hE).trans hTEU)
  obtain ⟨hF₁₁, hF₁₂, hF₂₁, hF₂₂⟩ := fromBlocks_inj.1 ((hbar F hF).trans hTFU)
  have hlo : ∀ X, (((sparseMul (sparseMul sT X) sU).take k).map (loCols k)).length ≤ k ∧
      (((sparseMul (sparseMul sT X) sU).take k).map (hiCols k)).length ≤ k ∧
      (((sparseMul (sparseMul sT X) sU).drop k).map (loCols k)).length ≤ r ∧
      (((sparseMul (sparseMul sT X) sU).drop k).map (hiCols k)).length ≤ r := fun X => by
    simp only [List.length_map, List.length_take, List.length_drop, length_sparseMul, lT]
    omega
  have lA : rA.length = k := by
    simp only [isShape, Bool.and_eq_true, beq_iff_eq] at hA
    exact hA.1
  refine ⟨⟨k, r, sT, sT', sU, sU', oneSparse k, oneSparse k, oneSparse r, oneSparse r, sK, rA⟩, ?_⟩
  simp only [SparseDecouplingCert.check, SparseDecouplingCert.bar, Bool.and_eq_true, beq_iff_eq,
    Nat.ble_eq, and_assoc]
  refine ⟨hN, hE, hF, lT, lU, lU', lK, lA, ?_, ?_,
    isZeroSparse_of_ofSparse_eq (hlo E).2.1 (((cU.sparseMul _).take k).map_hiCols hN.ge) hE₁₂,
    isZeroSparse_of_ofSparse_eq (hlo E).2.2.1 (colsLt_map_loCols k _) hE₂₁,
    isZeroSparse_of_ofSparse_eq (hlo E).2.2.2 (((cU.sparseMul _).drop k).map_hiCols hN.ge) hE₂₂,
    isLUOf_oneSparse (hlo E).1 (colsLt_map_loCols k _) hE₁₁,
    isLUOf_oneSparse (hlo F).2.2.2 (((cU.sparseMul _).drop k).map_hiCols hN.ge) hF₂₂, ?_, ?_⟩
  · exact eqSparse_oneSparse lT'.le lT.le cT (by
      rw [mT, mT', submatrix_mul_equiv, hT, submatrix_id_id])
  · exact eqSparse_oneSparse lU.le lU'.le cU' (by
      rw [mU, mU', submatrix_mul_equiv, hU, submatrix_id_id])
  · refine eqSparse_of_ofSparse_eq ((length_sparseMul _ _).trans_le (hlo F).2.2.2) (hlo F).2.2.1
      (cK.sparseMul _) (colsLt_map_loCols k _) ?_
    rw [ofSparse_sparseMul _ _ lK.le, hF₂₂, Matrix.one_mul, mK]
    exact hF₂₁.symm
  · refine eqSparse_of_ofSparse_eq (m := k) (n := k) ((length_sparseMul _ _).trans_le (hlo E).1)
      ((length_subSparse _ _).trans_le
        (max_le (hlo F).1 ((length_sparseMul _ _).trans_le (hlo F).2.1)))
      ((colsLt_sparseOfRows hA).sparseMul _)
      ((colsLt_map_loCols k _).subSparse (cK.sparseMul _)) ?_
    rw [ofSparse_sparseMul _ _ (by rw [length_sparseOfRows, lA]), hE₁₁, ofSparse_sparseOfRows, mA,
      ofSparse_subSparse, hF₁₁, ofSparse_sparseMul _ _ lK.le, hF₁₂, Matrix.zero_mul, sub_zero,
      Matrix.one_mul]

/-- **Every accepted decoupling has accepted input maps**, for every input matrix `G` with at most
`N` rows. -/
theorem SparseRealizationCert.exists_check {d : SparseDecouplingCert} (hd : d.check N E F = true)
    (hG : G.length ≤ N) : ∃ e : SparseRealizationCert, e.check d N E F G = true := by
  obtain ⟨m, hGc⟩ := exists_colsLt G
  simp only [SparseDecouplingCert.check, Bool.and_eq_true, beq_iff_eq, and_assoc] at hd
  obtain ⟨hN, -, -, lT, -, -, -, -, -, -, -, -, -, hLE, hLF, -⟩ := hd
  have hinv : ∀ {n : ℕ} {M : Matrix (Fin n) (Fin n) ℚ} (Y : Matrix (Fin n) (Fin m) ℚ),
      M.det ≠ 0 → M * (M⁻¹ * Y) = Y := fun Y hM => by
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hM), Matrix.one_mul]
  obtain ⟨W, lW, cW, mW⟩ := exists_sparse ((ofSparse d.r d.r (blk₂₂ d.k (d.bar F)))⁻¹ *
    ofSparse d.r m (sparseMul (d.T.drop d.k) G))
  obtain ⟨B, lB, cB, mB⟩ := exists_sparse ((ofSparse d.k d.k (blk₁₁ d.k (d.bar E)))⁻¹ *
    ofSparse d.k m (subSparse (sparseMul (d.T.take d.k) G)
      (sparseMul (blk₁₂ d.k (d.bar F)) W)))
  have hlb : ∀ X, (d.bar X).length = N := fun X => by
    rw [length_sparseMul, length_sparseMul, lT]
  refine ⟨⟨W, B⟩, ?_⟩
  simp only [SparseRealizationCert.check, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, and_assoc]
  refine ⟨hG, lW, lB, ?_, ?_⟩
  · refine eqSparse_of_ofSparse_eq (m := d.r) (n := m) ?_ ?_ (cW.sparseMul _) (hGc.sparseMul _) ?_
    · simp only [length_sparseMul, blk₂₂, List.length_map, List.length_drop, hlb]
      omega
    · simp only [length_sparseMul, List.length_drop, lT]
      omega
    · rw [ofSparse_sparseMul _ _ lW.le, mW, hinv _ (det_ne_zero_of_isLUOf hLF)]
  · refine eqSparse_of_ofSparse_eq (m := d.k) (n := m) ?_ ?_ (cB.sparseMul _)
      ((hGc.sparseMul _).subSparse (cW.sparseMul _)) ?_
    · simp only [length_sparseMul, blk₁₁, List.length_map, List.length_take, hlb]
      omega
    · simp only [length_subSparse, length_sparseMul, blk₁₂, List.length_map, List.length_take, hlb,
        lT]
      omega
    · rw [ofSparse_sparseMul _ _ lB.le, mB, hinv _ (det_ne_zero_of_isLUOf hLE)]

end Exists

end Cslib.LinearAlgebra
