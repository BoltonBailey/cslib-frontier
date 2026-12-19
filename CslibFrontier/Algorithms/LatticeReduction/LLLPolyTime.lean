/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LatticeReduction.LLL
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
import CslibFrontier.Computability.Circuit.Rational.Runtime.Determinant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Deterministic polynomial-time `3/4`-LLL basis reduction on integer tables

This module provides total, executable `3/4`-LLL lattice basis reduction on row-major integer
tables (`Cslib.LinearAlgebra.IntTable`) and certifies that it runs in deterministic polynomial time
on multi-tape Turing machines (`Turing.MultiTapeTM.ComputableInPolyTime`) with respect to
`Cslib.LinearAlgebra.IntTable.enc`.

## Row and column conventions

* `Cslib.Algorithms.LatticeReduction.lllIntTable` reduces the **rows** of a well-formed square
  full-rank `IntTable`, matching `Cslib.Algorithms.LatticeReduction.lll` entry-for-entry and
  returning malformed, non-square, or singular tables unchanged.
* `Cslib.Algorithms.LatticeReduction.lllIntTableCols` reduces the **columns** of a well-formed
  square full-rank `IntTable` by conjugating `lllIntTable` with row-major transposition, so clients
  representing lattice bases as matrix columns `fun j => WithLp.toLp 2 fun i => (B i j : ℝ)` obtain
  a `3/4`-reduced basis spanning the exact same column lattice.

## Main definitions

* `Cslib.Algorithms.LatticeReduction.lllIntTable`: total computable `3/4`-LLL reduction on the
  rows of an `IntTable`.
* `Cslib.Algorithms.LatticeReduction.lllIntTableCols`: total computable `3/4`-LLL reduction on the
  columns of an `IntTable`.

## Main results

* `Cslib.Algorithms.LatticeReduction.lllIntTable_ofMatrix_spec`: on every nonsingular `n × n`
  integer matrix `B`, `lllIntTable (RowTable.ofMatrix B)` returns `RowTable.ofMatrix B'` with
  `|B'.det| = |B.det|`, identical row `ℤ`-span, `IsReduced (3 / 4)`, and real linear independence.
* `Cslib.Algorithms.LatticeReduction.lllIntTableCols_ofMatrix_spec`: column-basis counterpart of
  `lllIntTable_ofMatrix_spec`.
* `Cslib.Algorithms.LatticeReduction.computableInPolyTime_lllIntTable`,
  `Cslib.Algorithms.LatticeReduction.computableInPolyTime_lllIntTableCols`: unconditional
  multi-tape Turing-machine polynomial-time certificates.

## References

* [A. K. Lenstra, H. W. Lenstra Jr. and L. Lovász, *Factoring polynomials with rational
  coefficients*][LenstraLenstraLovasz1982] (general background for the `3/4`-LLL algorithm (1.15)–
  (1.26) and its polynomial bit-size analysis; the termination and potential argument is reused
  directly from `CslibFrontier.Algorithms.LatticeReduction.LLL` and `Potential`).
-/

public section

namespace Cslib.Algorithms.LatticeReduction

open Cslib Cslib.LinearAlgebra InnerProductSpace Mathlib.Tactic.Matrix
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped Cslib.LinearAlgebra.IntTable Cslib.LinearAlgebra.RatTable Matrix

attribute [local irreducible] encRat encIntBin encNat encUnary IntTable.enc RatTable.enc

/-! ### 1. Transposition and `IntTable` / `Vector` / `Matrix` bridges -/

/-- Row-major transposition of an `IntTable`, producing a well-formed `numCols × numRows` table. -/
private def transposeIntTable (T : IntTable) : IntTable :=
  ⟨T.numCols, T.numRows, tabulateTable T.numCols T.numRows fun i j => T.entry j i⟩

private theorem wellFormed_transposeIntTable (T : IntTable) : (transposeIntTable T).WellFormed :=
  isTableShape_tabulateTable T.numCols T.numRows _

private theorem transposeIntTable_ofMatrix {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℤ) :
    transposeIntTable (RowTable.ofMatrix B) = RowTable.ofMatrix Bᵀ := by
  refine RowTable.eq_of_wellFormed_of_entry_eq
    (wellFormed_transposeIntTable _) (RowTable.wellFormed_ofMatrix _) rfl rfl ?_
  intro i hi j hj
  change i < n at hi
  change j < m at hj
  change rowEntry (tabulateTable n m fun r c => (RowTable.ofMatrix B).entry c r) i j =
    (RowTable.ofMatrix Bᵀ).entry i j
  rw [rowEntry_tabulateTable_of_lt _ hi hj, RowTable.entry_ofMatrix_of_lt _ hj hi,
    RowTable.entry_ofMatrix_of_lt _ hi hj, Matrix.transpose_apply]

@[local fun_prop]
private theorem computableInPolyTime_transposeIntTable :
    ComputableInPolyTime transposeIntTable IntTable.enc IntTable.enc := by
  unfold transposeIntTable
  exact IntTable.enc_mk_polyTime (by polytime) (by polytime)
    (computableInPolyTime_tabulateTable (by polytime) (by polytime) (by polytime))

private theorem intToEuclidean_apply {m : ℕ} (v : Fin m → ℤ) (k : Fin m) :
    intToEuclidean v k = (v k : ℝ) := by
  rw [intToEuclidean_eq_ratToEuclidean, ratToEuclidean_apply, Rat.cast_intCast]

private theorem intToEuclidean_eq_toLp {m : ℕ} (v : Fin m → ℤ) :
    intToEuclidean v = WithLp.toLp 2 fun k => (v k : ℝ) := by
  ext k
  exact intToEuclidean_apply v k

/-- Decidable check that an `IntTable` is square and well-formed. -/
private def intTableIsSquareWF (T : IntTable) : Bool :=
  decide (T.numRows = T.numCols) && decide (T.rows.length = T.numRows) &&
    T.rows.all fun row => decide (row.length = T.numCols)

private theorem intTableIsSquareWF_eq_true_iff (T : IntTable) :
    intTableIsSquareWF T = true ↔ (T.numRows = T.numCols ∧ T.WellFormed) := by
  unfold intTableIsSquareWF RowTable.WellFormed
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  tauto

/-- Decidable check that an `IntTable` is square, well-formed, and nonsingular. -/
private def intTableValid (T : IntTable) : Bool :=
  intTableIsSquareWF T && !decide (Cslib.Circuits.Rational.detRows T.rows = 0)

private theorem intTableValid_eq_true_iff (T : IntTable) :
    intTableValid T = true ↔
      (T.numRows = T.numCols ∧ T.WellFormed ∧ Cslib.Circuits.Rational.detRows T.rows ≠ 0) := by
  unfold intTableValid
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    intTableIsSquareWF_eq_true_iff]
  tauto

/-- `T` is a well-formed `n × n` `IntTable` whose entries match `B : Vector (Vector ℤ n) n`. -/
private def Represents {n : ℕ} (T : IntTable) (B : Vector (Vector ℤ n) n) : Prop :=
  T.numRows = n ∧ T.numCols = n ∧ T.WellFormed ∧ ∀ i j : Fin n, T.entry i.val j.val = B[i][j]

private def matrixToVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Vector (Vector ℤ n) n :=
  Vector.ofFn fun i => Vector.ofFn fun j => M i j

private def vecToMatrix {n : ℕ} (B : Vector (Vector ℤ n) n) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => B[i][j]

private theorem represents_ofMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    Represents (RowTable.ofMatrix M) (matrixToVec M) := by
  refine ⟨rfl, rfl, RowTable.wellFormed_ofMatrix M, fun i j => ?_⟩
  simp [matrixToVec]

private theorem eq_ofMatrix_of_represents {n : ℕ} {T : IntTable} {B : Vector (Vector ℤ n) n}
    (h : Represents T B) : T = RowTable.ofMatrix (vecToMatrix B) := by
  refine RowTable.eq_of_wellFormed_of_entry_eq h.2.2.1 (RowTable.wellFormed_ofMatrix _) h.1 h.2.1 ?_
  intro i hi j hj
  rw [RowTable.entry_ofMatrix_of_lt _ (h.1 ▸ hi) (h.2.1 ▸ hj)]
  exact h.2.2.2 ⟨i, h.1 ▸ hi⟩ ⟨j, h.2.1 ▸ hj⟩

private theorem detRows_eq_vecToMatrix_det {n : ℕ} {T : IntTable} {B : Vector (Vector ℤ n) n}
    (h : Represents T B) :
    Cslib.Circuits.Rational.detRows T.rows = (vecToMatrix B).det :=
  Cslib.Circuits.Rational.detRows_eq_det_of_rowEntry (vecToMatrix B)
    (h.2.2.1.1.trans h.1) (fun i j => h.2.2.2 i j)

private theorem linearIndependent_realRows_iff_det_ne_zero {n : ℕ} (B : Vector (Vector ℤ n) n) :
    LinearIndependent ℝ (realRows B) ↔ (vecToMatrix B).det ≠ 0 := by
  let M := vecToMatrix B
  have hgram : (Matrix.of fun i j => dotProduct (rows B i) (rows B j)) = M * Mᵀ := by
    ext i j
    simp [M, vecToMatrix, Matrix.mul_apply, dotProduct]
  rw [linearIndependent_realRows_iff, hgram, Matrix.det_mul, Matrix.det_transpose,
    mul_self_ne_zero]

private theorem abs_det_eq_of_span_rows_eq {n : ℕ} {B B' : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0)
    (hspan : Submodule.span ℤ (Set.range fun i => B' i) =
      Submodule.span ℤ (Set.range fun i => B i)) :
    |B'.det| = |B.det| ∧ B'.det ≠ 0 := by
  have hmem : ∀ M₁ M₂ : Matrix (Fin n) (Fin n) ℤ,
      (∀ i, M₁ i ∈ Submodule.span ℤ (Set.range fun r => M₂ r)) →
      ∃ U : Matrix (Fin n) (Fin n) ℤ, M₁ = U * M₂ := by
    intro M₁ M₂ h
    choose U hU using fun i => (Submodule.mem_span_range_iff_exists_fun ℤ).1 (h i)
    refine ⟨Matrix.of U, Matrix.ext fun i j => ?_⟩
    have hj := congrFun (hU i) j
    simpa [Matrix.mul_apply, dotProduct, Finset.sum_apply] using hj.symm
  obtain ⟨U, hU⟩ := hmem B' B fun i => hspan ▸ Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨V, hV⟩ := hmem B B' fun i => hspan.symm ▸ Submodule.subset_span ⟨i, rfl⟩
  have hdet1 : B'.det = U.det * B.det := by rw [hU, Matrix.det_mul]
  have hdet2 : B.det = V.det * B'.det := by rw [hV, Matrix.det_mul]
  have hVU : V.det * U.det = 1 := by
    have hmul : V.det * U.det * B.det = 1 * B.det := by rw [mul_assoc, ← hdet1, ← hdet2, one_mul]
    exact mul_right_cancel₀ hB hmul
  have hUabs : |U.det| = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hVU with ⟨_, hU1⟩ | ⟨_, hU1⟩ <;> simp [hU1]
  have habs : |B'.det| = |B.det| := by rw [hdet1, abs_mul, hUabs, one_mul]
  exact ⟨habs, fun h0 => hB (abs_eq_zero.1 (habs.symm.trans (by simp [h0])))⟩

/-! ### 2. Executable rational Gram–Schmidt on `IntTable` and Cramer bit-size bound -/

private def projCoeffList (m : ℕ) (g v : List ℚ) : ℚ :=
  ListMatrix.dotProduct m g v / ListMatrix.dotProduct m g g

private def initRatTable (T : IntTable) : RatTable :=
  RowTable.tabulate T.numRows T.numCols fun i k => (T.entry i k : ℚ)

private def gsStep (T : IntTable) (G : RatTable) (t : ℕ) : RatTable :=
  let m := T.numCols
  let bt : List ℚ := (List.range m).map fun k => (T.entry t k : ℚ)
  let coeffs : List ℚ := (List.range t).map fun j => projCoeffList m (G.rows.getD j []) bt
  let newRow : List ℚ := (List.range m).map fun k =>
    (T.entry t k : ℚ) - ((List.range t).map fun j => coeffs.getD j 0 * G.entry j k).sum
  ⟨T.numRows, m, (List.range T.numRows).map fun i => if i = t then newRow else G.rows.getD i []⟩

private def gramSchmidtIntTable (T : IntTable) : RatTable :=
  (List.range T.numRows).foldl (gsStep T) (initRatTable T)

private theorem projCoeffList_eq_projCoeff {m : ℕ} (g v : List ℚ) :
    projCoeffList m g v =
      projCoeff (fun k : Fin m => g.getD k.val 0) (fun k : Fin m => v.getD k.val 0) := by
  simp only [projCoeffList, projCoeff, ListMatrix.dotProduct_eq_sum_map_range, List.sum_map_range,
    dotProduct]

private theorem row_getD_eq_entry {α : Type*} [Zero α] (M : RowTable α) (i k : ℕ) :
    (M.rows.getD i []).getD k 0 = M.entry i k := rfl

private theorem gsStep_wellFormed (T : IntTable) {G : RatTable} (hG : G.WellFormed)
    (hr : G.numRows = T.numRows) (hc : G.numCols = T.numCols) (t : ℕ) :
    (gsStep T G t).numRows = T.numRows ∧ (gsStep T G t).numCols = T.numCols ∧
      (gsStep T G t).WellFormed := by
  refine ⟨rfl, rfl, by simp [gsStep], fun row hrow => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hrow
  have hi' : i < T.numRows := List.mem_range.mp hi
  split_ifs
  · simp [gsStep]
  · have hiG : i < G.rows.length := by rw [hG.1, hr]; exact hi'
    rw [List.getD_eq_getElem _ _ hiG]
    exact (hG.2 _ (List.getElem_mem hiG)).trans hc

private theorem gsStep_entry_of_ne (T : IntTable) (G : RatTable) {t i k : ℕ}
    (hi : i < T.numRows) (hne : i ≠ t) :
    (gsStep T G t).entry i k = G.entry i k := by
  simp only [RowTable.entry, gsStep, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, Option.map_some, Option.getD_some, ite_eq_right hne]

private theorem gsStep_entry_self (T : IntTable) (G : RatTable) {t k : ℕ}
    (ht : t < T.numRows) (hk : k < T.numCols) :
    (gsStep T G t).entry t k =
      (T.entry t k : ℚ) -
        ∑ j ∈ Finset.Iio (⟨t, ht⟩ : Fin T.numRows),
          projCoeff (fun l : Fin T.numCols => G.entry j.val l.val)
            (fun l : Fin T.numCols => (T.entry t l.val : ℚ)) * G.entry j.val k := by
  simp only [RowTable.entry, gsStep, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range ht, Option.map_some, Option.getD_some, ↓reduceIte,
    List.getElem?_range hk]
  congr 1
  rw [List.sum_map_range]
  refine Finset.sum_nbij (i := fun j : Fin t => (⟨j.val, j.isLt.trans ht⟩ : Fin T.numRows))
    (fun j _ => Finset.mem_Iio.2 (Fin.mk_lt_mk.2 j.isLt))
    (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
    (fun j hj => ⟨⟨j.val, Fin.lt_def.1 (Finset.mem_Iio.1 hj)⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    fun j _ => ?_
  simp only [List.getElem?_range j.isLt, Option.map_some, Option.getD_some]
  congr 1
  rw [projCoeffList_eq_projCoeff]
  congr 1
  funext l
  simp [List.getD_eq_getElem?_getD, l.isLt]

/-- Partial invariant for `gramSchmidtIntTable` after orthogonalizing rows `0, …, t - 1`. -/
private def GSInv (T : IntTable) (t : ℕ) (G : RatTable) : Prop :=
  G.numRows = T.numRows ∧ G.numCols = T.numCols ∧ G.WellFormed ∧
    (∀ i : Fin T.numRows, i.val < t →
      ratToEuclidean (fun k : Fin T.numCols => G.entry i.val k.val) =
        gramSchmidt ℝ (fun l : Fin T.numRows => intToEuclidean fun k : Fin T.numCols =>
          T.entry l.val k.val) i) ∧
    (∀ i : Fin T.numRows, t ≤ i.val →
      ∀ k : Fin T.numCols, G.entry i.val k.val = (T.entry i.val k.val : ℚ))

private theorem gsInv_init (T : IntTable) : GSInv T 0 (initRatTable T) := by
  refine ⟨rfl, rfl, RowTable.wellFormed_tabulate _ _ _,
    fun _ hi => absurd hi (Nat.not_lt_zero _), fun i _ k => ?_⟩
  exact RowTable.entry_tabulate_of_lt _ i.isLt k.isLt

private theorem gsInv_step (T : IntTable) {t : ℕ} (ht : t < T.numRows) {G : RatTable}
    (hG : GSInv T t G) : GSInv T (t + 1) (gsStep T G t) := by
  obtain ⟨hr, hc, hwf, hlt, hge⟩ := hG
  obtain ⟨hr', hc', hwf'⟩ := gsStep_wellFormed T hwf hr hc t
  refine ⟨hr', hc', hwf', fun i hi => ?_, fun i hi k => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · have hne : i.val ≠ t := hi.ne
      have hent : ∀ k : Fin T.numCols, (gsStep T G t).entry i.val k.val = G.entry i.val k.val :=
        fun k => gsStep_entry_of_ne T G i.isLt hne
      simp_rw [hent]
      exact hlt i hi
    · obtain rfl : i = ⟨t, ht⟩ := Fin.ext hi
      have hent : (fun k : Fin T.numCols => (gsStep T G t).entry t k.val) =
          fun k : Fin T.numCols =>
            (T.entry t k.val : ℚ) -
              ∑ j ∈ Finset.Iio (⟨t, ht⟩ : Fin T.numRows),
                projCoeff (fun l : Fin T.numCols => G.entry j.val l.val)
                  (fun l : Fin T.numCols => (T.entry t l.val : ℚ)) * G.entry j.val k.val :=
        funext fun k => gsStep_entry_self T G ht k.isLt
      rw [hent, ratToEuclidean_sub_sum, gramSchmidt_def, ← intToEuclidean_eq_ratToEuclidean]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := hlt j (Fin.lt_def.1 (Finset.mem_Iio.1 hj))
      simp [Submodule.starProjection_singleton, cast_projCoeff, hj',
        ← intToEuclidean_eq_ratToEuclidean]
  · rw [gsStep_entry_of_ne T G i.isLt (by omega)]
    exact hge i (by omega) k

private theorem gsInv_foldl (T : IntTable) :
    ∀ t ≤ T.numRows, GSInv T t ((List.range t).foldl (gsStep T) (initRatTable T)) := by
  intro t ht
  induction t with
  | zero => exact gsInv_init T
  | succ t ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact gsInv_step T ht (ih (Nat.le_of_succ_le ht))

private theorem gramSchmidtIntTable_spec (T : IntTable) :
    GSInv T T.numRows (gramSchmidtIntTable T) :=
  gsInv_foldl T T.numRows le_rfl

private theorem ratToEuclidean_injective {m : ℕ} :
    Function.Injective (ratToEuclidean (m := m)) := by
  intro v w h
  funext k
  have hk := congrArg (fun x : EuclideanSpace ℝ (Fin m) => x k) h
  simpa only [ratToEuclidean_apply, Rat.cast_inj] using hk

private theorem gramSchmidtIntTable_entry_eq {n : ℕ} {T : IntTable} {B : Vector (Vector ℤ n) n}
    (h : Represents T B) (i j : Fin n) :
    (gramSchmidtIntTable T).entry i.val j.val = (gramSchmidtRows B)[i][j] := by
  rcases T with ⟨nr, nc, rowsT⟩
  dsimp only [Represents] at h
  obtain ⟨rfl, hnc, hwf, hent⟩ := h
  subst nc
  have hgs := gramSchmidtIntTable_spec ⟨nr, nr, rowsT⟩
  have h1 : ratToEuclidean
      (fun k : Fin nr => (gramSchmidtIntTable ⟨nr, nr, rowsT⟩).entry i.val k.val) =
      gramSchmidt ℝ (realRows B) i := by
    convert hgs.2.2.2.1 i i.isLt using 2
    funext l
    rw [realRows_eq_intToEuclidean]
    congr 1
    funext k
    exact (rows_apply B l k).trans (hent l k).symm
  have h2 : ratToEuclidean (fun k : Fin nr => (gramSchmidtRows B)[i][k]) =
      gramSchmidt ℝ (realRows B) i :=
    (isGramSchmidtRows_gramSchmidtRows B).ratToEuclidean_eq i
  exact congrFun (ratToEuclidean_injective (h1.trans h2.symm)) j

/-! ### 3. Cramer/Gram-determinant integrality and denominator bounds for Gram–Schmidt -/

private theorem linearIndependent_filter_gramSchmidt_ne_zero {n m : ℕ}
    (b : Fin n → EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    let S := (Finset.Iio i).filter fun j => gramSchmidt ℝ b j ≠ 0
    LinearIndependent ℝ (fun u : S => b u.val) ∧
      Submodule.span ℝ (Set.range fun u : S => b u.val) = Submodule.span ℝ (b '' Set.Iio i) := by
  intro S
  have hsub_span : Submodule.span ℝ (Set.range fun u : S => b u.val) ≤
      Submodule.span ℝ (b '' Set.Iio i) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨u, rfl⟩
    exact Submodule.subset_span ⟨u.val, Finset.mem_Iio.1 (Finset.mem_filter.1 u.property).1, rfl⟩
  have hmem_span : ∀ j : Fin n, j < i →
      b j ∈ Submodule.span ℝ (Set.range fun u : S => b u.val) := by
    intro j hj
    induction j using WellFoundedLT.induction with
    | _ j ih =>
      by_cases h0 : gramSchmidt ℝ b j = 0
      · have hbj : b j ∈ Submodule.span ℝ (b '' Set.Iio j) := by
          have h1 := gramSchmidt_sub_mem_span_Iio ℝ b j
          rw [h0, zero_sub] at h1
          exact neg_mem_iff.1 h1
        refine (Submodule.span_le.2 ?_) hbj
        rintro _ ⟨l, hl, rfl⟩
        exact ih l hl (hl.trans hj)
      · exact Submodule.subset_span ⟨⟨j, Finset.mem_filter.2 ⟨Finset.mem_Iio.2 hj, h0⟩⟩, rfl⟩
  have hspan_eq : Submodule.span ℝ (Set.range fun u : S => b u.val) =
      Submodule.span ℝ (b '' Set.Iio i) :=
    le_antisymm hsub_span (Submodule.span_le.2 fun _ ⟨j, hj, hx⟩ => hx ▸ hmem_span j hj)
  refine ⟨?_, hspan_eq⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  obtain ⟨u₀, hu₀⟩ := hne
  have hnonempty : (Finset.univ.filter fun u : S => c u ≠ 0).Nonempty :=
    ⟨u₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu₀⟩⟩
  let umax := (Finset.univ.filter fun u : S => c u ≠ 0).max' hnonempty
  have humax_mem : c umax ≠ 0 := (Finset.mem_filter.1 (Finset.max'_mem _ hnonempty)).2
  have hinner : inner ℝ (gramSchmidt ℝ b umax.val) (∑ u : S, c u • b u.val) = 0 := by
    rw [hc, inner_zero_right]
  rw [inner_sum, Finset.sum_eq_single_of_mem umax (Finset.mem_univ _)] at hinner
  · rw [inner_smul_right, inner_gramSchmidt_self_right] at hinner
    have hg0 : gramSchmidt ℝ b umax.val ≠ 0 := (Finset.mem_filter.1 umax.property).2
    have hnorm : ‖gramSchmidt ℝ b umax.val‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hg0)
    exact humax_mem ((mul_eq_zero.1 hinner).resolve_right hnorm)
  · intro u _ hu_ne
    rw [inner_smul_right]
    by_cases hcu : c u = 0
    · simp [hcu]
    · have hle : u ≤ umax := Finset.le_max' _ u (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcu⟩)
      have hlt : u.val < umax.val := lt_of_le_of_ne hle (fun heq => hu_ne (Subtype.ext heq))
      rw [gramSchmidt_inv_triangular ℝ b hlt, mul_zero]

private theorem gramSchmidt_exists_common_den {n m : ℕ} (b : Fin n → Fin m → ℤ) {Msq : ℕ}
    (hM : ∀ j : Fin n, ‖intToEuclidean (b j)‖ ^ 2 ≤ (Msq : ℝ))
    (i : Fin n) (v : Fin m → ℚ)
    (hv : ratToEuclidean v = gramSchmidt ℝ (fun l => intToEuclidean (b l)) i) :
    ∃ d : ℕ, 0 < d ∧ d ≤ (Msq + 1) ^ n ∧ ∀ k : Fin m, ∃ z : ℤ, (v k : ℚ) * (d : ℚ) = (z : ℚ) := by
  let bE : Fin n → EuclideanSpace ℝ (Fin m) := fun l => intToEuclidean (b l)
  let S := (Finset.Iio i).filter fun j => gramSchmidt ℝ bE j ≠ 0
  obtain ⟨hliS, hspanS⟩ := linearIndependent_filter_gramSchmidt_ne_zero bE i
  let MZ : Matrix S S ℤ := Matrix.of fun u w => dotProduct (b u.val) (b w.val)
  let MR : Matrix S S ℝ := Matrix.gram ℝ (fun u : S => bE u.val)
  have hMR_eq : MR = (Int.castRingHom ℝ).mapMatrix MZ := by
    ext u w
    simp [MR, MZ, Matrix.gram_apply, bE, intToEuclidean_eq_ratToEuclidean, inner_ratToEuclidean,
      dotProduct]
  have hdetR_eq : MR.det = (MZ.det : ℝ) := by
    rw [hMR_eq, ← RingHom.map_det, eq_intCast]
  have hdet_pos_R : 0 < MR.det := by
    rw [det_gram_eq_prod_norm_gramSchmidt_sq]
    exact Finset.prod_pos fun u _ => pow_pos (norm_pos_iff.2 (gramSchmidt_ne_zero u hliS)) 2
  have hdet_pos : 0 < MZ.det := Int.cast_pos.1 (hdetR_eq ▸ hdet_pos_R)
  have hdet_le_R : (MZ.det : ℝ) ≤ ((Msq + 1 : ℕ) : ℝ) ^ n := by
    rw [← hdetR_eq, det_gram_eq_prod_norm_gramSchmidt_sq]
    have hcard : Fintype.card S ≤ n := by simpa using Finset.card_le_card (Finset.subset_univ S)
    have hle1 : ∏ u : S, ‖gramSchmidt ℝ (fun w : S => bE w.val) u‖ ^ 2 ≤
        ∏ _u : S, ((Msq + 1 : ℕ) : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun u _ =>
        ((pow_le_pow_left₀ (norm_nonneg _) (norm_gramSchmidt_le ℝ _ u) 2).trans (hM u.val)).trans
          (by cast_linarith)
    rw [Finset.prod_const, Finset.card_univ] at hle1
    exact hle1.trans (pow_le_pow_right₀ (by norm_cast; omega) hcard)
  let d : ℕ := MZ.det.natAbs
  have hd_cast : (d : ℤ) = MZ.det := Int.natAbs_of_nonneg hdet_pos.le
  have hdiff : bE i - gramSchmidt ℝ bE i ∈ Submodule.span ℝ (Set.range fun u : S => bE u.val) := by
    rw [hspanS, ← neg_sub]
    exact neg_mem (gramSchmidt_sub_mem_span_Iio ℝ bE i)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hdiff
  let rZ : S → ℤ := fun u => dotProduct (b u.val) (b i)
  have hsys : MR *ᵥ c = fun u => (rZ u : ℝ) := by
    funext u
    have horth : inner ℝ (bE u.val) (gramSchmidt ℝ bE i) = 0 := by
      rw [real_inner_comm]
      exact gramSchmidt_inv_triangular ℝ bE (Finset.mem_Iio.1 (Finset.mem_filter.1 u.property).1)
    have h1 : ∑ w : S, inner ℝ (bE u.val) (c w • bE w.val) = inner ℝ (bE u.val) (bE i) := by
      rw [← inner_sum, hc, inner_sub_right, horth, sub_zero]
    have hmul : (MR *ᵥ c) u = ∑ w : S, inner ℝ (bE u.val) (c w • bE w.val) := by
      simp [Matrix.mulVec, dotProduct, MR, Matrix.gram_apply, inner_smul_right, mul_comm]
    rw [hmul, h1]
    simp [bE, rZ, intToEuclidean_eq_ratToEuclidean, inner_ratToEuclidean, dotProduct]
  let wZ : S → ℤ := (Matrix.adjugate MZ) *ᵥ rZ
  have hwc : ∀ u : S, (d : ℝ) * c u = (wZ u : ℝ) := by
    have hadj := congrArg (fun x => (Matrix.adjugate MR) *ᵥ x) hsys
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
    intro u
    have hu := congrFun hadj u
    rw [Pi.smul_apply, smul_eq_mul, hdetR_eq, ← hd_cast, Int.cast_natCast] at hu
    rw [hu, hMR_eq, ← RingHom.map_adjugate]
    simp only [wZ, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
    rfl
  refine ⟨d, Int.natAbs_pos.2 hdet_pos.ne', ?_,
    fun k => ⟨(d : ℤ) * b i k - ∑ u : S, wZ u * b u.val k, ?_⟩⟩
  · rw [← hd_cast, Int.cast_natCast] at hdet_le_R
    exact_mod_cast hdet_le_R
  · apply Rat.cast_injective (α := ℝ)
    have hvg : (v k : ℝ) = (gramSchmidt ℝ bE i) k := by
      simpa only [ratToEuclidean_apply] using
        congrArg (fun x : EuclideanSpace ℝ (Fin m) => x k) hv
    have hck : (gramSchmidt ℝ bE i) k = (b i k : ℝ) - ∑ u : S, c u * (b u.val k : ℝ) := by
      have h' := congrArg (fun x => (WithLp.linearEquiv 2 ℝ (Fin m → ℝ) x) k) hc
      rw [map_sum, Finset.sum_apply, map_sub, Pi.sub_apply] at h'
      simp only [map_smul, Pi.smul_apply, smul_eq_mul] at h'
      change ∑ u : S, c u * (bE u.val) k = (bE i) k - (gramSchmidt ℝ bE i) k at h'
      simp only [bE, intToEuclidean_apply] at h'
      linarith
    push_cast
    rw [hvg, hck, mul_comm, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun u _ => by rw [← mul_assoc, hwc u]

private theorem gramSchmidt_denom_and_num_bound {n m : ℕ} (b : Fin n → Fin m → ℤ) {Msq : ℕ}
    (hM : ∀ j : Fin n, ‖intToEuclidean (b j)‖ ^ 2 ≤ (Msq : ℝ))
    (i : Fin n) (v : Fin m → ℚ)
    (hv : ratToEuclidean v = gramSchmidt ℝ (fun l => intToEuclidean (b l)) i) :
    ∀ k : Fin m, (v k).den ≤ (Msq + 1) ^ n ∧ (v k).num.natAbs ≤ (Msq + 1) ^ (n + 1) := by
  obtain ⟨d, hd_pos, hd_le, hmul⟩ := gramSchmidt_exists_common_den b hM i v hv
  intro k
  obtain ⟨zk, hzk⟩ := hmul k
  have hden_le : (v k).den ≤ (Msq + 1) ^ n := by
    have hvk_eq : v k = (zk : ℚ) / ((d : ℤ) : ℚ) := by
      rw [Int.cast_natCast]; exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr hd_pos.ne') hzk
    have h1 := Rat.den_intCast_div_le zk (Int.natCast_ne_zero.mpr hd_pos.ne')
    rw [← hvk_eq, Int.natAbs_natCast] at h1
    exact h1.trans hd_le
  have hvk_le : |(v k : ℝ)| ≤ ((Msq + 1 : ℕ) : ℝ) := by
    have h1 : |(v k : ℝ)| ≤ ‖gramSchmidt ℝ (fun l => intToEuclidean (b l)) i‖ := by
      have hvg : (v k : ℝ) = (gramSchmidt ℝ (fun l => intToEuclidean (b l)) i) k := by
        simpa only [ratToEuclidean_apply] using
          congrArg (fun x : EuclideanSpace ℝ (Fin m) => x k) hv
      rw [hvg]
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (gramSchmidt ℝ (fun l => intToEuclidean (b l)) i) k
    have h2 : ‖intToEuclidean (b i)‖ ≤ ((Msq + 1 : ℕ) : ℝ) := by
      have hnn := norm_nonneg (intToEuclidean (b i))
      have hsq := hM i
      cast_nlinarith only [hnn, hsq]
    exact h1.trans ((norm_gramSchmidt_le ℝ _ i).trans h2)
  have hnum_R : ((v k).num.natAbs : ℝ) ≤ ((Msq + 1 : ℕ) : ℝ) ^ (n + 1) := by
    have hq : (v k : ℝ) = ((v k).num : ℝ) / ((v k).den : ℝ) := by
      exact_mod_cast (Rat.num_div_den (v k)).symm
    have hden_pos : (0 : ℝ) < ((v k).den : ℝ) := Nat.cast_pos.2 (v k).pos
    have hnum_eq : ((v k).num.natAbs : ℝ) = |(v k : ℝ)| * ((v k).den : ℝ) := by
      rw [hq, abs_div, abs_of_pos hden_pos, div_mul_cancel₀ _ hden_pos.ne', ← Int.cast_natCast,
        Int.natCast_natAbs, Int.cast_abs]
    rw [hnum_eq, pow_succ']
    exact mul_le_mul hvk_le (by exact_mod_cast hden_le) (Nat.cast_nonneg _) (by positivity)
  exact ⟨hden_le, by exact_mod_cast hnum_R⟩

/-! ### 4. Executable LLL loop on `IntTable` and lockstep bridge to `LLL.lll` -/

private def gsCoeffTable (G : RatTable) (T : IntTable) (i j : ℕ) : ℚ :=
  let m := T.numCols
  let bi : List ℚ := (List.range m).map fun k => (T.entry i k : ℚ)
  projCoeffList m (G.rows.getD j []) bi

private def subRowTable (T : IntTable) (i j : ℕ) (r : ℤ) : IntTable :=
  ⟨T.numRows, T.numCols,
    tabulateTable T.numRows T.numCols fun row col =>
      if row = i then T.entry i col - r * T.entry j col else T.entry row col⟩

private def reduceStepTable (G : RatTable) (T : IntTable) (i j : ℕ) : IntTable :=
  subRowTable T i j (round (gsCoeffTable G T i j))

private def reduceRowTable (G : RatTable) (i t : ℕ) (T : IntTable) : IntTable :=
  ((List.range (min t i)).reverse).foldl (fun acc j => reduceStepTable G acc i j) T

private def swapRowsTable (T : IntTable) (i j : ℕ) : IntTable :=
  ⟨T.numRows, T.numCols,
    tabulateTable T.numRows T.numCols fun row col =>
      if row = i then T.entry j col
      else if row = j then T.entry i col
      else T.entry row col⟩

private def exchangeCondTable (G : RatTable) (T : IntTable) (i j : ℕ) : Bool :=
  let m := T.numCols
  let gi := G.rows.getD i []
  let gj := G.rows.getD j []
  let ni := ListMatrix.dotProduct m gi gi
  let nj := ListMatrix.dotProduct m gj gj
  let mu := gsCoeffTable G T j i
  decide ((3 / 4 : ℚ) * ni ≤ nj + mu * mu * ni)

private def lllStep (st : IntTable × ℕ) : IntTable × ℕ :=
  let T := st.1
  let k := st.2
  if k < T.numRows then
    if k = 0 then (T, 1)
    else
      let G := gramSchmidtIntTable T
      let T₁ := reduceStepTable G T k (k - 1)
      if exchangeCondTable G T₁ (k - 1) k then
        (reduceRowTable G k (k - 1) T₁, k + 1)
      else
        (swapRowsTable T₁ (k - 1) k, k - 1)
  else (T, k)

private def tableSqNormSum (T : IntTable) : ℕ :=
  (((List.range T.numRows).map fun i =>
    ListMatrix.dotProduct T.numCols (T.rows.getD i []) (T.rows.getD i [])).sum).toNat

private def lllFuel (T : IntTable) : ℕ :=
  if intTableValid T then
    T.numRows +
      2 * (3 * (((tableSqNormSum T).size - 1) + 1) * (T.numRows * (T.numRows - 1) / 2) + 1)
  else 0

/-- Total computable `3/4`-LLL basis reduction on the **rows** of an `IntTable`.
Well-formed square full-rank `n × n` tables are reduced identically to
`Cslib.Algorithms.LatticeReduction.lll`; malformed, non-square, or singular tables are returned
unchanged. -/
def lllIntTable (T : IntTable) : IntTable :=
  (lllStep^[lllFuel T] (T, 0)).1

/-- Total computable `3/4`-LLL basis reduction on the **columns** of an `IntTable`.
Well-formed square full-rank `n × n` tables are reduced by conjugating `lllIntTable` with
row-major transposition; malformed, non-square, or singular tables are returned unchanged. -/
def lllIntTableCols (T : IntTable) : IntTable :=
  if intTableValid T then transposeIntTable (lllIntTable (transposeIntTable T)) else T

private theorem subRowTable_represents {n : ℕ} {T : IntTable} {B : Vector (Vector ℤ n) n}
    (h : Represents T B) (i j : Fin n) (r : ℤ) :
    Represents (subRowTable T i.val j.val r) (subRow B i j r) := by
  refine ⟨h.1, h.2.1, isTableShape_tabulateTable _ _ _, fun row col => ?_⟩
  change rowEntry (tabulateTable T.numRows T.numCols _) row.val col.val = _
  rw [rowEntry_tabulateTable_of_lt _ (h.1 ▸ row.isLt) (h.2.1 ▸ col.isLt)]
  have hrow := congrFun (congrFun (rows_subRow B i j r) row) col
  rw [rows_apply] at hrow
  rw [hrow]
  by_cases hri : row = i
  · subst hri
    simp [h.2.2.2 row col, h.2.2.2 j col]
  · have hne : row.val ≠ i.val := Fin.val_ne_of_ne hri
    simp [hne, Function.update_of_ne hri, h.2.2.2 row col]

private theorem gsCoeffTable_eq {n : ℕ} {T : IntTable} {B : Vector (Vector ℤ n) n}
    (h : Represents T B) {G : RatTable} {Gv : Vector (Vector ℚ n) n}
    (hG : ∀ r c : Fin n, G.entry r.val c.val = Gv[r][c]) (i j : Fin n) :
    gsCoeffTable G T i.val j.val = gsCoeff Gv B i j := by
  unfold gsCoeffTable gsCoeff
  rw [h.2.1, projCoeffList_eq_projCoeff]
  congr 1
  · funext k; exact hG j k
  · funext k; simp [List.getD_eq_getElem?_getD, k.isLt, h.2.2.2 i k]

private theorem reduceStepTable_represents {n : ℕ} {T : IntTable} {B : Vector (Vector ℤ n) n}
    (h : Represents T B) {G : RatTable} {Gv : Vector (Vector ℚ n) n}
    (hG : ∀ r c : Fin n, G.entry r.val c.val = Gv[r][c]) (i j : Fin n) :
    Represents (reduceStepTable G T i.val j.val) (reduceStep Gv B i j) := by
  rw [reduceStepTable, reduceStep_eq, gsCoeffTable_eq h hG i j]
  exact subRowTable_represents h i j _

private theorem reduceRowTable_represents {n : ℕ} {G : RatTable} {Gv : Vector (Vector ℚ n) n}
    (hG : ∀ r c : Fin n, G.entry r.val c.val = Gv[r][c]) (i : Fin n) :
    ∀ (t : ℕ) (_ht : t ≤ i.val) {T : IntTable} {B : Vector (Vector ℤ n) n},
    Represents T B →
    Represents (reduceRowTable G i.val t T) (reduceRow Gv i t B) := by
  intro t
  induction t with
  | zero => intro _ _ _ h; simpa [reduceRowTable] using h
  | succ t ih =>
    intro ht T B h
    have htn : t < n := by have := i.isLt; omega
    have hmin1 : min (t + 1) i.val = t + 1 := Nat.min_eq_left ht
    have hmin2 : min t i.val = t := Nat.min_eq_left (Nat.le_of_succ_le ht)
    simp only [reduceRowTable, hmin1, List.range_succ, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.foldl_cons, reduceRow_succ, htn,
      dite_true]
    simpa only [reduceRowTable, hmin2] using
      ih (Nat.le_of_succ_le ht) (reduceStepTable_represents h hG i ⟨t, htn⟩)

private theorem swapRowsTable_represents {n : ℕ} {T : IntTable} {B : Vector (Vector ℤ n) n}
    (h : Represents T B) (i j : Fin n) :
    Represents (swapRowsTable T i.val j.val) (swapRows B i j) := by
  refine ⟨h.1, h.2.1, isTableShape_tabulateTable _ _ _, fun row col => ?_⟩
  change rowEntry (tabulateTable T.numRows T.numCols _) row.val col.val = _
  rw [rowEntry_tabulateTable_of_lt _ (h.1 ▸ row.isLt) (h.2.1 ▸ col.isLt)]
  have hrow := congrFun (congrFun (rows_swapRows B i j) row) col
  rw [rows_apply, Function.comp_apply, rows_apply] at hrow
  rw [hrow, Equiv.swap_apply_def]
  by_cases h1 : row = i
  · subst h1; simp [h.2.2.2 j col]
  · by_cases h2 : row = j
    · subst h2; simp [h1, Fin.val_ne_of_ne h1, h.2.2.2 i col]
    · simp [h1, h2, Fin.val_ne_of_ne h1, Fin.val_ne_of_ne h2, h.2.2.2 row col]

private theorem exchangeCondTable_eq {n : ℕ} {T : IntTable} {B : Vector (Vector ℤ n) n}
    (h : Represents T B) {G : RatTable} {Gv : Vector (Vector ℚ n) n}
    (hG : ∀ r c : Fin n, G.entry r.val c.val = Gv[r][c]) (i j : Fin n) :
    exchangeCondTable G T i.val j.val = decide (exchangeCondQ (3 / 4) Gv B i j) := by
  have hdot : ∀ r : Fin n,
      ListMatrix.dotProduct T.numCols (G.rows.getD r.val []) (G.rows.getD r.val []) =
        dotProduct (fun k : Fin n => Gv[r][k]) (fun k : Fin n => Gv[r][k]) := by
    intro r
    rw [h.2.1, ListMatrix.dotProduct_eq_sum_map_range, List.sum_map_range, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [row_getD_eq_entry, hG r k]
  simp only [exchangeCondTable, exchangeCondQ, gsCoeffTable_eq h hG j i, hdot i, hdot j, sq]

private theorem lllStep_iterate_of_ge {T : IntTable} {k : ℕ} (hk : ¬ k < T.numRows) :
    ∀ fuel : ℕ, lllStep^[fuel] (T, k) = (T, k) := by
  intro fuel
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply, lllStep, ite_eq_right hk, ih]

private theorem lllStep_iterate_represents {n : ℕ} :
    ∀ (fuel : ℕ) {T : IntTable} {B : Vector (Vector ℤ n) n} (k : ℕ),
    Represents T B → Represents (lllStep^[fuel] (T, k)).1 (lllLoop (3 / 4) fuel B k) := by
  intro fuel
  induction fuel with
  | zero => intro T B k h; simpa using h
  | succ fuel ih =>
    intro T B k h
    rw [Function.iterate_succ_apply, lllStep, lllLoop_succ]
    dsimp only
    rw [h.1]
    by_cases hk : k < n
    · simp only [hk, dite_true, ↓reduceIte]
      by_cases h0 : k = 0
      · simp only [h0, ↓reduceIte]
        exact ih 1 h
      · simp only [h0, ↓reduceIte]
        have hG : ∀ r c : Fin n,
            (gramSchmidtIntTable T).entry r.val c.val = (gramSchmidtRows B)[r][c] :=
          gramSchmidtIntTable_entry_eq h
        have h1 := reduceStepTable_represents h hG ⟨k, hk⟩ ⟨k - 1, by omega⟩
        rw [exchangeCondTable_eq h1 hG ⟨k - 1, by omega⟩ ⟨k, hk⟩]
        by_cases hex : exchangeCondQ (3 / 4) (gramSchmidtRows B)
            (reduceStep (gramSchmidtRows B) B ⟨k, hk⟩ ⟨k - 1, by omega⟩)
            ⟨k - 1, by omega⟩ ⟨k, hk⟩
        · simp only [↓reduceIte, hex]
          exact ih (k + 1) (reduceRowTable_represents hG ⟨k, hk⟩ (k - 1) (Nat.sub_le k 1) h1)
        · simp only [↓reduceIte, hex]
          exact ih (k - 1) (swapRowsTable_represents h1 ⟨k - 1, by omega⟩ ⟨k, hk⟩)
    · simp only [hk, dite_false, ↓reduceIte]
      have hge : ¬ k < T.numRows := by rw [h.1]; exact hk
      rw [lllStep_iterate_of_ge hge fuel]
      exact h

private theorem tableSqNormSum_eq {n : ℕ} {T : IntTable} {B : Vector (Vector ℤ n) n}
    (h : Represents T B) : tableSqNormSum T = sqNormSum B := by
  rw [tableSqNormSum, sqNormSum_eq, h.1, h.2.1, List.sum_map_range]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ListMatrix.dotProduct_eq_sum_map_range, List.sum_map_range, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [row_getD_eq_entry, h.2.2.2 i j, rows_apply]

private theorem lllFuel_eq_of_represents {n : ℕ} {T : IntTable} {B : Vector (Vector ℤ n) n}
    (h : Represents T B) (hdet : (vecToMatrix B).det ≠ 0) :
    lllFuel T = n + 2 * (swapBudget n (sqNormSum B) + 1) := by
  have hval : intTableValid T = true := (intTableValid_eq_true_iff T).2
    ⟨h.1.trans h.2.1.symm, h.2.2.1, by rw [detRows_eq_vecToMatrix_det h]; exact hdet⟩
  have hlog : (sqNormSum B).size - 1 = Nat.log 2 (sqNormSum B) := by
    rcases eq_or_ne (sqNormSum B) 0 with h0 | h0
    · simp [h0]
    · rw [Nat.size_eq_log_two_add_one h0, Nat.add_sub_cancel]
  simp only [lllFuel, hval, ↓reduceIte, h.1, tableSqNormSum_eq h, swapBudget, hlog]

/-! ### 5. Exact correctness theorems for `lllIntTable` and `lllIntTableCols` -/

private theorem intTableValid_eq_false_of_not_wellFormed {T : IntTable}
    (h : ¬ (T.numRows = T.numCols ∧ T.WellFormed)) : intTableValid T = false := by
  cases hv : intTableValid T
  · rfl
  · have h' := (intTableValid_eq_true_iff T).1 hv
    exact absurd ⟨h'.1, h'.2.1⟩ h

private theorem intTableValid_ofMatrix {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    intTableValid (RowTable.ofMatrix B) = decide (B.det ≠ 0) := by
  have hrep := represents_ofMatrix B
  have hM : vecToMatrix (matrixToVec B) = B := by ext i j; simp [vecToMatrix, matrixToVec]
  have hdet : Cslib.Circuits.Rational.detRows (RowTable.ofMatrix B).rows = B.det := by
    rw [detRows_eq_vecToMatrix_det hrep, hM]
  exact Bool.eq_iff_iff.2 <| by
    simp [intTableValid_eq_true_iff, RowTable.wellFormed_ofMatrix, hdet]

/-- `lllIntTable` returns non-square or malformed tables unchanged. -/
theorem lllIntTable_eq_self_of_not_wellFormed {T : IntTable}
    (h : ¬ (T.numRows = T.numCols ∧ T.WellFormed)) : lllIntTable T = T := by
  simp [lllIntTable, lllFuel, intTableValid_eq_false_of_not_wellFormed h]

/-- `lllIntTable` returns singular square matrices unchanged. -/
theorem lllIntTable_ofMatrix_of_det_eq_zero {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det = 0) : lllIntTable (RowTable.ofMatrix B) = RowTable.ofMatrix B := by
  simp [lllIntTable, lllFuel, intTableValid_ofMatrix, hB]

/-- `lllIntTable (RowTable.ofMatrix B)` is always a well-formed `n × n` `IntTable`. -/
theorem lllIntTable_wellFormed_ofMatrix {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    (lllIntTable (RowTable.ofMatrix B)).numRows = n ∧
      (lllIntTable (RowTable.ofMatrix B)).numCols = n ∧
      (lllIntTable (RowTable.ofMatrix B)).WellFormed := by
  by_cases hB : B.det = 0
  · rw [lllIntTable_ofMatrix_of_det_eq_zero hB]
    exact ⟨rfl, rfl, RowTable.wellFormed_ofMatrix B⟩
  · have hrep := represents_ofMatrix B
    have hres := lllStep_iterate_represents (lllFuel (RowTable.ofMatrix B)) 0 hrep
    exact ⟨hres.1, hres.2.1, hres.2.2.1⟩

/-- Exact row-basis correctness of `lllIntTable` on every nonsingular `n × n` integer matrix `B`,
proved by direct bridge to `Cslib.Algorithms.LatticeReduction.{isReduced_lll, span_lll}`. -/
theorem lllIntTable_ofMatrix_spec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) :
    ∃ B' : Matrix (Fin n) (Fin n) ℤ,
      lllIntTable (RowTable.ofMatrix B) = RowTable.ofMatrix B' ∧
      |B'.det| = |B.det| ∧
      B'.det ≠ 0 ∧
      Submodule.span ℤ (Set.range fun i => intToEuclidean (B' i)) =
        Submodule.span ℤ (Set.range fun i => intToEuclidean (B i)) ∧
      IsReduced (3 / 4) (fun i => intToEuclidean (B' i)) ∧
      LinearIndependent ℝ (fun i => intToEuclidean (B' i)) := by
  let Bv := matrixToVec B
  have hrep := represents_ofMatrix B
  have hM : vecToMatrix Bv = B := by ext i j; simp [vecToMatrix, Bv, matrixToVec]
  have hrowsB : rows Bv = fun i => B i := by funext i j; simp [Bv, matrixToVec]
  have hli : LinearIndependent ℝ (realRows Bv) :=
    (linearIndependent_realRows_iff_det_ne_zero Bv).2 (hM.symm ▸ hB)
  have hfuel : lllFuel (RowTable.ofMatrix B) = n + 2 * (swapBudget n (sqNormSum Bv) + 1) :=
    lllFuel_eq_of_represents hrep (hM.symm ▸ hB)
  have hrep' : Represents (lllIntTable (RowTable.ofMatrix B)) (lll Bv) := by
    rw [lllIntTable, hfuel, lll_eq_lllLoop]
    exact lllStep_iterate_represents _ 0 hrep
  let B' := vecToMatrix (lll Bv)
  have hrowsB' : rows (lll Bv) = fun i => B' i := by funext i j; simp [B', vecToMatrix]
  have hrealB' : realRows (lll Bv) = fun i => intToEuclidean (B' i) := by
    funext i; rw [realRows_eq_intToEuclidean, hrowsB']
  have hrealB : realRows Bv = fun i => intToEuclidean (B i) := by
    funext i; rw [realRows_eq_intToEuclidean, hrowsB]
  have hspanZ : Submodule.span ℤ (Set.range fun i => B' i) =
      Submodule.span ℤ (Set.range fun i => B i) := by
    simpa only [hrowsB', hrowsB] using span_lll Bv
  have hspanE : Submodule.span ℤ (Set.range fun i => intToEuclidean (B' i)) =
      Submodule.span ℤ (Set.range fun i => intToEuclidean (B i)) := by
    simpa only [← hrealB', ← hrealB, span_realRows, hrowsB', hrowsB] using
      congrArg (Submodule.map intToEuclidean) hspanZ
  obtain ⟨hred, hli'⟩ := isReduced_lll Bv hli
  obtain ⟨habs, hdet'⟩ := abs_det_eq_of_span_rows_eq hB hspanZ
  exact ⟨B', eq_ofMatrix_of_represents hrep', habs, hdet', hspanE,
    hrealB' ▸ hred, hrealB' ▸ hli'⟩

/-- `lllIntTableCols` returns non-square or malformed tables unchanged. -/
theorem lllIntTableCols_eq_self_of_not_wellFormed {T : IntTable}
    (h : ¬ (T.numRows = T.numCols ∧ T.WellFormed)) : lllIntTableCols T = T := by
  simp [lllIntTableCols, intTableValid_eq_false_of_not_wellFormed h]

/-- `lllIntTableCols` returns singular square matrices unchanged. -/
theorem lllIntTableCols_ofMatrix_of_det_eq_zero {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det = 0) : lllIntTableCols (RowTable.ofMatrix B) = RowTable.ofMatrix B := by
  simp [lllIntTableCols, intTableValid_ofMatrix, hB]

/-- `lllIntTableCols (RowTable.ofMatrix B)` is always a well-formed `n × n` `IntTable`. -/
theorem lllIntTableCols_wellFormed_ofMatrix {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    (lllIntTableCols (RowTable.ofMatrix B)).numRows = n ∧
      (lllIntTableCols (RowTable.ofMatrix B)).numCols = n ∧
      (lllIntTableCols (RowTable.ofMatrix B)).WellFormed := by
  by_cases hB : B.det = 0
  · rw [lllIntTableCols_ofMatrix_of_det_eq_zero hB]
    exact ⟨rfl, rfl, RowTable.wellFormed_ofMatrix B⟩
  · have hval : intTableValid (RowTable.ofMatrix B) = true := by
      simp [intTableValid_ofMatrix, hB]
    rw [lllIntTableCols, ite_eq_left hval, transposeIntTable_ofMatrix]
    have hwf := lllIntTable_wellFormed_ofMatrix Bᵀ
    exact ⟨hwf.2.1, hwf.1, wellFormed_transposeIntTable _⟩

/-- Exact column-basis correctness of `lllIntTableCols` on every nonsingular `n × n` integer
matrix `B`: returns `RowTable.ofMatrix B'` with `|B'.det| = |B.det|`, `B'.det ≠ 0`, identical
column `ℤ`-span, `IsReduced (3 / 4)` on the column basis, and real linear independence. -/
theorem lllIntTableCols_ofMatrix_spec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) :
    ∃ B' : Matrix (Fin n) (Fin n) ℤ,
      lllIntTableCols (RowTable.ofMatrix B) = RowTable.ofMatrix B' ∧
      |B'.det| = |B.det| ∧
      B'.det ≠ 0 ∧
      Submodule.span ℤ (Set.range fun j : Fin n =>
          (WithLp.toLp 2 fun i : Fin n => (B' i j : ℝ) : EuclideanSpace ℝ (Fin n))) =
        Submodule.span ℤ (Set.range fun j : Fin n =>
          (WithLp.toLp 2 fun i : Fin n => (B i j : ℝ) : EuclideanSpace ℝ (Fin n))) ∧
      IsReduced (3 / 4) (fun j : Fin n =>
        (WithLp.toLp 2 fun i : Fin n => (B' i j : ℝ) : EuclideanSpace ℝ (Fin n))) ∧
      LinearIndependent ℝ (fun j : Fin n =>
        (WithLp.toLp 2 fun i : Fin n => (B' i j : ℝ) : EuclideanSpace ℝ (Fin n))) := by
  have hBt : Bᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  obtain ⟨C, hCeq, hCabs, hCdet, hCspan, hCred, hCli⟩ := lllIntTable_ofMatrix_spec Bᵀ hBt
  have hval : intTableValid (RowTable.ofMatrix B) = true := by
    simp [intTableValid_ofMatrix, hB]
  have hcolC : (fun j : Fin n => intToEuclidean (C j)) = fun j : Fin n =>
      (WithLp.toLp 2 fun i : Fin n => (Cᵀ i j : ℝ) : EuclideanSpace ℝ (Fin n)) := by
    funext j; exact intToEuclidean_eq_toLp (C j)
  have hcolB : (fun j : Fin n => intToEuclidean (Bᵀ j)) = fun j : Fin n =>
      (WithLp.toLp 2 fun i : Fin n => (B i j : ℝ) : EuclideanSpace ℝ (Fin n)) := by
    funext j; exact intToEuclidean_eq_toLp (Bᵀ j)
  refine ⟨Cᵀ, ?_, ?_, ?_, hcolC ▸ hcolB ▸ hCspan, hcolC ▸ hCred, hcolC ▸ hCli⟩
  · rw [lllIntTableCols, ite_eq_left hval, transposeIntTable_ofMatrix, hCeq,
      transposeIntTable_ofMatrix]
  · simpa only [Matrix.det_transpose] using hCabs
  · simpa only [Matrix.det_transpose] using hCdet

/-! ### 6. Encoding-length bounds and polynomial-time component certificates -/

private theorem intTable_rowSqNorm_le (T : IntTable) (i : Fin T.numRows) :
    ‖intToEuclidean (fun k : Fin T.numCols => T.entry i.val k.val)‖ ^ 2 ≤
      ((T.numCols * 2 ^ (2 * (IntTable.enc T).length) : ℕ) : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ k : Fin T.numCols,
      ‖(intToEuclidean fun l => T.entry i.val l.val) k‖ ^ 2 ≤
        ((2 ^ (2 * (IntTable.enc T).length) : ℕ) : ℝ) := by
    intro k
    rw [intToEuclidean_apply, Real.norm_eq_abs, sq_abs]
    have habs := IntTable.natAbs_entry_lt_two_pow_enc T i.val k.val
    have hsq : (T.entry i.val k.val).natAbs ^ 2 ≤ 2 ^ (2 * (IntTable.enc T).length) := by
      calc (T.entry i.val k.val).natAbs ^ 2 ≤ (2 ^ (IntTable.enc T).length) ^ 2 :=
            Nat.pow_le_pow_left habs.le 2
        _ = 2 ^ (2 * (IntTable.enc T).length) := by rw [← pow_mul, mul_comm]
    have hcast : ((T.entry i.val k.val : ℝ)) ^ 2 =
        (((T.entry i.val k.val).natAbs ^ 2 : ℕ) : ℝ) := by
      rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq, Int.cast_pow]
    rw [hcast]
    exact_mod_cast hsq
  calc ∑ k : Fin T.numCols, ‖(intToEuclidean fun l => T.entry i.val l.val) k‖ ^ 2
      ≤ ∑ _k : Fin T.numCols, ((2 ^ (2 * (IntTable.enc T).length) : ℕ) : ℝ) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = ((T.numCols * 2 ^ (2 * (IntTable.enc T).length) : ℕ) : ℝ) := by simp

@[local fun_prop]
private theorem computableInPolyTime_ratTableRow {α : Type} {encIn : α ↪ List Bool}
    {M : α → RatTable} {i : α → ℕ}
    (hM : ComputableInPolyTime M encIn RatTable.enc)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun a => (M a).rows.getD (i a) []) encIn (encList encRat) :=
  listGetDWithInput (by fun_prop) hi []

@[local fun_prop]
private theorem computableInPolyTime_ratListDotProduct {α : Type} {encIn : α ↪ List Bool}
    {m : α → ℕ} {v w : α → List ℚ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hv : ComputableInPolyTime v encIn (encList encRat))
    (hw : ComputableInPolyTime w encIn (encList encRat)) :
    ComputableInPolyTime (fun a => ListMatrix.dotProduct (m a) (v a) (w a)) encIn encRat := by
  simp only [ListMatrix.dotProduct_eq_sum_map_range]
  polytime

@[local fun_prop]
private theorem computableInPolyTime_projCoeffList {α : Type} {encIn : α ↪ List Bool}
    {m : α → ℕ} {g v : α → List ℚ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hg : ComputableInPolyTime g encIn (encList encRat))
    (hv : ComputableInPolyTime v encIn (encList encRat)) :
    ComputableInPolyTime (fun a => projCoeffList (m a) (g a) (v a)) encIn encRat := by
  polytime [projCoeffList]

@[local fun_prop]
private theorem computableInPolyTime_initRatTable :
    ComputableInPolyTime initRatTable IntTable.enc RatTable.enc := by
  polytime [initRatTable, RowTable.tabulate]

@[local fun_prop]
private theorem computableInPolyTime_gsStep :
    ComputableInPolyTime (fun p : (IntTable × RatTable) × ℕ => gsStep p.1.1 p.1.2 p.2)
      (encProd (encProd IntTable.enc RatTable.enc) encUnary) RatTable.enc := by
  polytime [gsStep]

private def gsStateSizeBound (L : ℕ) : ℕ :=
  let bNum := (L + 1) * (3 * L + 1)
  let bDen := L * (3 * L + 1)
  2 * L + 1 + (2 * L + 1 + L * (2 * (L * (2 * (2 * (bNum + 1) + (bDen + 1) + 3) + 1)) + 1))

private theorem length_encRatTable_of_gsInv {T : IntTable} {t : ℕ} {G : RatTable}
    (hG : GSInv T t G) : (RatTable.enc G).length ≤ gsStateSizeBound (IntTable.enc T).length := by
  set L := (IntTable.enc T).length
  obtain ⟨hr, hc, hwf, hlt, hge⟩ := hG
  have hTLr : T.numRows ≤ L := IntTable.numRows_le_length_enc T
  have hTLc : T.numCols ≤ L := IntTable.numCols_le_length_enc T
  let Msq := T.numCols * 2 ^ (2 * L)
  have hMsq1 : Msq + 1 ≤ 2 ^ (3 * L + 1) := by
    dsimp only [Msq]; nat_log
  set bNum := (L + 1) * (3 * L + 1)
  set bDen := L * (3 * L + 1)
  have hent : ∀ i < G.numRows, ∀ k < G.numCols,
      (encRat (G.entry i k)).length ≤ 2 * (bNum + 1) + (bDen + 1) + 3 := by
    intro i hi k hk
    have hi' : i < T.numRows := hr ▸ hi
    have hk' : k < T.numCols := hc ▸ hk
    have hnd : (G.entry i k).num.natAbs ≤ 2 ^ bNum ∧ (G.entry i k).den ≤ 2 ^ bDen := by
      by_cases hit : i < t
      · have hbd := gramSchmidt_denom_and_num_bound
          (fun l : Fin T.numRows => fun c : Fin T.numCols => T.entry l.val c.val)
          (intTable_rowSqNorm_le T) ⟨i, hi'⟩
          (fun c : Fin T.numCols => G.entry i c.val) (hlt ⟨i, hi'⟩ hit) ⟨k, hk'⟩
        refine ⟨hbd.2.trans ((Nat.pow_le_pow_left hMsq1 _).trans ?_),
          hbd.1.trans ((Nat.pow_le_pow_left hMsq1 _).trans ?_)⟩
        · rw [← pow_mul, mul_comm]; exact Nat.pow_le_pow_right (by omega)
            (Nat.mul_le_mul_right _ (Nat.add_le_add_right hTLr 1))
        · rw [← pow_mul, mul_comm]; exact Nat.pow_le_pow_right (by omega)
            (Nat.mul_le_mul_right _ hTLr)
      · rw [hge ⟨i, hi'⟩ (Nat.le_of_not_lt hit) ⟨k, hk'⟩]
        refine ⟨?_, by simpa only [Rat.den_intCast] using Nat.one_le_two_pow⟩
        simpa only [Rat.num_intCast] using
          (IntTable.natAbs_entry_lt_two_pow_enc T i k).le.trans
            (Nat.pow_le_pow_right (by omega) (by dsimp only [bNum]; nlinarith))
    have h1 := length_encRat_le (G.entry i k) hnd.1 hnd.2
    have hsz1 : (2 ^ bNum).size ≤ bNum + 1 := by nat_log
    have hsz2 : (2 ^ bDen).size ≤ bDen + 1 := by nat_log
    omega
  refine (RatTable.length_enc_le hwf hent).trans ?_
  rw [hr, hc]
  dsimp only [gsStateSizeBound, bNum, bDen]
  gcongr

@[local fun_prop]
private theorem computableInPolyTime_gramSchmidtIntTable :
    ComputableInPolyTime gramSchmidtIntTable IntTable.enc RatTable.enc := by
  unfold gramSchmidtIntTable
  have hpoly : PolyBounded (fun T : IntTable => (IntTable.enc T).length)
      (fun T => gsStateSizeBound (IntTable.enc T).length) := by
    dsimp only [gsStateSizeBound]; growth_poly
  refine (ComputableInPolyTime.foldlWith_spec
    (encP := IntTable.enc) (encA := encUnary) (encB := RatTable.enc)
    (par := id) (list := fun T => List.range T.numRows)
    (init := initRatTable) (step := gsStep)
    .id' (by polytime) computableInPolyTime_initRatTable computableInPolyTime_gsStep
    (fun T consumed G => ∃ t ≤ T.numRows, consumed = List.range t ∧ GSInv T t G)
    (fun T => ⟨0, Nat.zero_le _, rfl, gsInv_init T⟩)
    (fun T consumed G c hpre ⟨t, ht, hcon, hinv⟩ => ?_)
    hpoly
    (fun T _ G _ ⟨_, _, _, hinv⟩ => length_encRatTable_of_gsInv hinv)).1
  have hlen := hpre.length_le
  simp only [hcon, List.length_append, List.length_range, List.length_singleton] at hlen
  have ht' : t < T.numRows := by omega
  have hc_eq : c = t := by
    have hget := hpre.getElem (by simp [hcon] : t < (consumed ++ [c]).length)
    simpa [hcon] using hget
  rw [hc_eq]
  exact ⟨t + 1, ht', by simp only [hcon, List.range_succ], gsInv_step T ht' hinv⟩

@[local fun_prop]
private theorem computableInPolyTime_gramSchmidtIntTable' {α : Type} {encIn : α ↪ List Bool}
    {T : α → IntTable} (hT : ComputableInPolyTime T encIn IntTable.enc) :
    ComputableInPolyTime (fun a => gramSchmidtIntTable (T a)) encIn RatTable.enc :=
  computableInPolyTime_gramSchmidtIntTable.comp hT

@[local fun_prop]
private theorem computableInPolyTime_gsCoeffTable {α : Type} {encIn : α ↪ List Bool}
    {G : α → RatTable} {T : α → IntTable} {i j : α → ℕ}
    (hG : ComputableInPolyTime G encIn RatTable.enc)
    (hT : ComputableInPolyTime T encIn IntTable.enc)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun a => gsCoeffTable (G a) (T a) (i a) (j a)) encIn encRat := by
  polytime [gsCoeffTable]

@[local fun_prop]
private theorem computableInPolyTime_subRowTable {α : Type} {encIn : α ↪ List Bool}
    {T : α → IntTable} {i j : α → ℕ} {r : α → ℤ}
    (hT : ComputableInPolyTime T encIn IntTable.enc)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary)
    (hr : ComputableInPolyTime r encIn encIntBin) :
    ComputableInPolyTime (fun a => subRowTable (T a) (i a) (j a) (r a)) encIn IntTable.enc := by
  unfold subRowTable
  exact IntTable.enc_mk_polyTime (by polytime) (by polytime)
    (computableInPolyTime_tabulateTable (by polytime) (by polytime) (by polytime))

@[local fun_prop]
private theorem computableInPolyTime_reduceStepTable {α : Type} {encIn : α ↪ List Bool}
    {G : α → RatTable} {T : α → IntTable} {i j : α → ℕ}
    (hG : ComputableInPolyTime G encIn RatTable.enc)
    (hT : ComputableInPolyTime T encIn IntTable.enc)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun a => reduceStepTable (G a) (T a) (i a) (j a)) encIn IntTable.enc := by
  polytime [reduceStepTable]

@[local fun_prop]
private theorem computableInPolyTime_swapRowsTable {α : Type} {encIn : α ↪ List Bool}
    {T : α → IntTable} {i j : α → ℕ}
    (hT : ComputableInPolyTime T encIn IntTable.enc)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun a => swapRowsTable (T a) (i a) (j a)) encIn IntTable.enc := by
  unfold swapRowsTable
  exact IntTable.enc_mk_polyTime (by polytime) (by polytime)
    (computableInPolyTime_tabulateTable (by polytime) (by polytime) (by polytime))

@[local fun_prop]
private theorem computableInPolyTime_exchangeCondTable {α : Type} {encIn : α ↪ List Bool}
    {G : α → RatTable} {T : α → IntTable} {i j : α → ℕ}
    (hG : ComputableInPolyTime G encIn RatTable.enc)
    (hT : ComputableInPolyTime T encIn IntTable.enc)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun a => exchangeCondTable (G a) (T a) (i a) (j a)) encIn encBool := by
  polytime [exchangeCondTable]

private theorem abs_round_le_add_one {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    [FloorRing α] (x : α) : |(round x : α)| ≤ |x| + 1 := by
  have h1 := abs_sub_round x
  have h2 := abs_sub_abs_le_abs_sub (round x : α) x
  rw [abs_sub_comm] at h2
  linarith

private theorem abs_ratDotProduct_self_ge {m : ℕ} {G : RatTable} {j : ℕ}
    (hne : ListMatrix.dotProduct m (G.rows.getD j []) (G.rows.getD j []) ≠ 0) :
    (1 : ℚ) / ((2 ^ (2 * (RatTable.enc G).length) : ℕ) : ℚ) ≤
      ListMatrix.dotProduct m (G.rows.getD j []) (G.rows.getD j []) := by
  set L := (RatTable.enc G).length
  set r := G.rows.getD j []
  rw [ListMatrix.dotProduct_eq_sum_map_range, List.sum_map_range] at hne ⊢
  have hex : ∃ k : Fin m, r.getD k.val 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Finset.sum_eq_zero fun k _ => by rw [h k, mul_zero])
  obtain ⟨k, hk0⟩ := hex
  have hklt : k.val < r.length := by
    by_contra h
    exact hk0 (List.getD_eq_default r 0 (not_lt.1 h))
  set q := r.getD k.val 0
  have hq_mem : q ∈ r := by
    rw [show q = r[k.val] from List.getD_eq_getElem _ _ hklt]
    exact List.getElem_mem hklt
  have hden : q.den < 2 ^ L := (RatTable.natAbs_num_and_den_lt_two_pow_enc hq_mem).2
  have hnum : (1 : ℚ) ≤ |(q.num : ℚ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast Int.natAbs_pos.2 (Rat.num_ne_zero.2 hk0)
  have hinv : (1 : ℚ) / ((2 ^ L : ℕ) : ℚ) ≤ |q| := by
    rw [← Rat.num_div_den q, abs_div, abs_of_pos (a := (q.den : ℚ)) (Nat.cast_pos.2 q.pos)]
    exact (one_div_le_one_div_of_le (Nat.cast_pos.2 q.pos) (by exact_mod_cast hden.le)).trans
      (div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _))
  have hsq : (1 : ℚ) / ((2 ^ (2 * L) : ℕ) : ℚ) ≤ q * q := by
    have hpow : ((2 ^ (2 * L) : ℕ) : ℚ) = ((2 ^ L : ℕ) : ℚ) ^ 2 := by
      rw [mul_comm, pow_mul, Nat.cast_pow]
    have h1 : ((1 : ℚ) / ((2 ^ L : ℕ) : ℚ)) ^ 2 ≤ |q| ^ 2 :=
      pow_le_pow_left₀ (by positivity) hinv 2
    rw [div_pow, one_pow, ← hpow, sq_abs, sq] at h1
    exact h1
  exact hsq.trans (Finset.single_le_sum
    (f := fun l : Fin m => r.getD l.val 0 * r.getD l.val 0)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ k))

private theorem natAbs_round_gsCoeffTable_le {G : RatTable} {acc : IntTable} {i j L_T B : ℕ}
    (hm : acc.numCols ≤ L_T) (hBi : ∀ c < acc.numCols, (acc.entry i c).natAbs < 2 ^ B) :
    (round (gsCoeffTable G acc i j)).natAbs ≤
      2 ^ (B + 3 * (RatTable.enc G).length + L_T) + 1 := by
  set L_G := (RatTable.enc G).length
  set r := G.rows.getD j []
  set m := acc.numCols
  by_cases hden : ListMatrix.dotProduct m r r = 0
  · dsimp only [gsCoeffTable, projCoeffList]
    rw [show ListMatrix.dotProduct acc.numCols (G.rows.getD j []) (G.rows.getD j []) = 0 from hden,
      div_zero, round_zero, Int.natAbs_zero]
    exact Nat.zero_le _
  · have hge := abs_ratDotProduct_self_ge (m := m) (G := G) (j := j) hden
    have hnum : |ListMatrix.dotProduct m r ((List.range m).map fun k => (acc.entry i k : ℚ))| ≤
        ((2 ^ (B + L_G + L_T) : ℕ) : ℚ) := by
      rw [ListMatrix.dotProduct_eq_sum_map_range, List.sum_map_range]
      have hterm : ∀ k : Fin m,
          |r.getD k.val 0 * (((List.range m).map fun c => (acc.entry i c : ℚ)).getD k.val 0)| ≤
            ((2 ^ (B + L_G) : ℕ) : ℚ) := by
        intro k
        rw [abs_mul, show ((List.range m).map fun c => (acc.entry i c : ℚ)).getD k.val 0 =
            (acc.entry i k.val : ℚ) by simp [List.getD_eq_getElem?_getD, k.isLt]]
        have hrk : |r.getD k.val 0| ≤ ((2 ^ L_G : ℕ) : ℚ) := by
          by_cases hk : k.val < r.length
          · rw [List.getD_eq_getElem _ _ hk, ← Rat.num_div_den r[k.val], abs_div,
              abs_of_pos (a := (r[k.val].den : ℚ)) (Nat.cast_pos.2 r[k.val].pos)]
            have hq := (RatTable.natAbs_num_and_den_lt_two_pow_enc (List.getElem_mem hk)).1
            refine (div_le_self (abs_nonneg _) (by exact_mod_cast r[k.val].pos)).trans ?_
            rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
            exact_mod_cast hq.le
          · rw [List.getD_eq_default _ _ (by omega), abs_zero]
            exact Nat.cast_nonneg _
        have hak : |(acc.entry i k.val : ℚ)| ≤ ((2 ^ B : ℕ) : ℚ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          exact_mod_cast (hBi k.val k.isLt).le
        exact (mul_le_mul hrk hak (abs_nonneg _) (by positivity)).trans_eq
          (by rw [← Nat.cast_mul, ← pow_add, add_comm])
      calc |∑ k : Fin m, r.getD k.val 0 *
            (((List.range m).map fun c => (acc.entry i c : ℚ)).getD k.val 0)|
          ≤ ∑ k : Fin m, |r.getD k.val 0 *
              (((List.range m).map fun c => (acc.entry i c : ℚ)).getD k.val 0)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin m, ((2 ^ (B + L_G) : ℕ) : ℚ) := Finset.sum_le_sum fun k _ => hterm k
        _ = (m : ℚ) * ((2 ^ (B + L_G) : ℕ) : ℚ) := by simp
        _ ≤ ((2 ^ L_T : ℕ) : ℚ) * ((2 ^ (B + L_G) : ℕ) : ℚ) := by
            gcongr
            exact_mod_cast (hm.trans (Nat.lt_two_pow_self (n := L_T)).le)
        _ = ((2 ^ (B + L_G + L_T) : ℕ) : ℚ) := by rw [← Nat.cast_mul, ← pow_add, add_comm]
    have hcoeff : |gsCoeffTable G acc i j| ≤ ((2 ^ (B + 3 * L_G + L_T) : ℕ) : ℚ) := by
      unfold gsCoeffTable projCoeffList
      have hden_pos : 0 < ListMatrix.dotProduct m r r := lt_of_lt_of_le (by positivity) hge
      rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
      calc |ListMatrix.dotProduct m r _| ≤ ((2 ^ (B + L_G + L_T) : ℕ) : ℚ) := hnum
        _ = ((2 ^ (B + 3 * L_G + L_T) : ℕ) : ℚ) * ((1 : ℚ) / ((2 ^ (2 * L_G) : ℕ) : ℚ)) := by
            have hpow : 2 ^ (B + 3 * L_G + L_T) = 2 ^ (B + L_G + L_T) * 2 ^ (2 * L_G) := by
              rw [← pow_add, show B + 3 * L_G + L_T = B + L_G + L_T + 2 * L_G by omega]
            rw [hpow, Nat.cast_mul]
            field_simp
        _ ≤ ((2 ^ (B + 3 * L_G + L_T) : ℕ) : ℚ) * ListMatrix.dotProduct m r r := by gcongr
    have hrndZ : ((round (gsCoeffTable G acc i j)).natAbs : ℚ) ≤
        ((2 ^ (B + 3 * L_G + L_T) + 1 : ℕ) : ℚ) := by
      rw [← Int.cast_natCast (R := ℚ), Int.natCast_natAbs, Int.cast_abs, Nat.cast_add, Nat.cast_one]
      exact (abs_round_le_add_one _).trans (by linarith)
    exact_mod_cast hrndZ

private def reduceRowDelta (G : RatTable) (T : IntTable) : ℕ :=
  3 * (RatTable.enc G).length + 2 * (IntTable.enc T).length + 2

private def reduceRowSizeBound (L_G L_T t : ℕ) : ℕ :=
  let b := L_T + t * (3 * L_G + 2 * L_T + 2)
  2 * L_T + 1 + (2 * L_T + 1 + L_T * (2 * (L_T * (2 * (b + 1) + 1)) + 1))

private theorem reduceStepTable_entry_growth {G : RatTable} {T₀ acc : IntTable} {i j s : ℕ}
    (hj_ne : j ≠ i) (hr : acc.numRows = T₀.numRows) (hc : acc.numCols = T₀.numCols)
    (hne_bd : ∀ r c, r ≠ i → (acc.entry r c).natAbs < 2 ^ (IntTable.enc T₀).length)
    (hi_bd : ∀ c, (acc.entry i c).natAbs <
      2 ^ ((IntTable.enc T₀).length + s * reduceRowDelta G T₀)) :
    let acc' := reduceStepTable G acc i j
    acc'.numRows = T₀.numRows ∧ acc'.numCols = T₀.numCols ∧ acc'.WellFormed ∧
      (∀ r c, r ≠ i → (acc'.entry r c).natAbs < 2 ^ (IntTable.enc T₀).length) ∧
      (∀ c, (acc'.entry i c).natAbs <
        2 ^ ((IntTable.enc T₀).length + (s + 1) * reduceRowDelta G T₀)) := by
  intro acc'
  set L_G := (RatTable.enc G).length
  set L_T := (IntTable.enc T₀).length
  set B := L_T + s * reduceRowDelta G T₀
  have hwf' : acc'.WellFormed := isTableShape_tabulateTable _ _ _
  have hcols_le : acc.numCols ≤ L_T := hc ▸ IntTable.numCols_le_length_enc T₀
  have hrnd := natAbs_round_gsCoeffTable_le (G := G) (acc := acc) (i := i) (j := j)
    hcols_le (fun c _ => hi_bd c)
  refine ⟨hr, hc, hwf', fun r c hrne => ?_, fun c => ?_⟩
  · by_cases hrc : r < acc.numRows ∧ c < acc.numCols
    · change (rowEntry (tabulateTable acc.numRows acc.numCols _) r c).natAbs < 2 ^ L_T
      rw [rowEntry_tabulateTable_of_lt _ hrc.1 hrc.2, ite_eq_right hrne]
      exact hne_bd r c hrne
    · rw [RowTable.WellFormed.entry_eq_zero hwf' hrc]; exact Nat.two_pow_pos _
  · by_cases hrc : i < acc.numRows ∧ c < acc.numCols
    · change (rowEntry (tabulateTable acc.numRows acc.numCols _) i c).natAbs < _
      rw [rowEntry_tabulateTable_of_lt _ hrc.1 hrc.2, ite_eq_left rfl]
      have h1 : (acc.entry i c - round (gsCoeffTable G acc i j) * acc.entry j c).natAbs ≤
          (acc.entry i c).natAbs +
            (round (gsCoeffTable G acc i j)).natAbs * (acc.entry j c).natAbs := by
        simpa only [Int.natAbs_mul] using
          Int.natAbs_sub_le (acc.entry i c) (round (gsCoeffTable G acc i j) * acc.entry j c)
      have h2 := hi_bd c
      have hmul : (round (gsCoeffTable G acc i j)).natAbs * (acc.entry j c).natAbs <
          (2 ^ (B + 3 * L_G + L_T) + 1) * 2 ^ L_T :=
        Nat.mul_lt_mul_of_le_of_lt hrnd (hne_bd j c hj_ne) (by positivity)
      have hstep_eq : L_T + (s + 1) * reduceRowDelta G T₀ = B + reduceRowDelta G T₀ := by
        dsimp only [B]; ring
      rw [hstep_eq]
      have hpow_le : 2 ^ B + (2 ^ (B + 3 * L_G + L_T) + 1) * 2 ^ L_T ≤
          2 ^ (B + reduceRowDelta G T₀) := by
        dsimp only [reduceRowDelta]
        have ha : 2 ^ B ≤ 2 ^ (B + 3 * L_G + 2 * L_T) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hb : 2 ^ L_T ≤ 2 ^ (B + 3 * L_G + 2 * L_T) :=
          Nat.pow_le_pow_right (by omega) (by dsimp only [B]; omega)
        have hc' : 2 ^ (B + 3 * L_G + L_T) * 2 ^ L_T = 2 ^ (B + 3 * L_G + 2 * L_T) := by
          rw [← pow_add]; congr 1; omega
        have hd : 2 ^ (B + (3 * L_G + 2 * L_T + 2)) = 4 * 2 ^ (B + 3 * L_G + 2 * L_T) := by
          rw [show B + (3 * L_G + 2 * L_T + 2) = (B + 3 * L_G + 2 * L_T) + 2 by omega, pow_add]
          ring
        rw [Nat.add_mul, one_mul, hc', hd]; omega
      omega
    · rw [RowTable.WellFormed.entry_eq_zero hwf' hrc]; exact Nat.two_pow_pos _

private theorem computableInPolyTime_reduceRowTable :
    ComputableInPolyTime (fun p : ((RatTable × ℕ) × ℕ) × IntTable =>
        reduceRowTable p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd RatTable.enc encUnary) encUnary) IntTable.enc) IntTable.enc := by
  unfold reduceRowTable
  let encP := encProd RatTable.enc encUnary
  let encL1 := encProd encP encUnary
  let encIn := encProd encL1 IntTable.enc
  let stepFn : (RatTable × ℕ) → IntTable → ℕ → IntTable :=
    fun par acc j => reduceStepTable par.1 acc par.2 j
  let inv : (((RatTable × ℕ) × ℕ) × IntTable) → List ℕ → IntTable → Prop := fun p consumed acc =>
    acc.numRows = p.2.numRows ∧ acc.numCols = p.2.numCols ∧
      (consumed = [] → acc = p.2) ∧ (consumed ≠ [] → acc.WellFormed) ∧
      (∀ r c, r ≠ p.1.1.2 → (acc.entry r c).natAbs < 2 ^ (IntTable.enc p.2).length) ∧
      (∀ c, (acc.entry p.1.1.2 c).natAbs <
        2 ^ ((IntTable.enc p.2).length + consumed.length * reduceRowDelta p.1.1.1 p.2))
  have hpoly : PolyBounded (fun p => (encIn p).length)
      (fun p => max (IntTable.enc p.2).length
        (reduceRowSizeBound (RatTable.enc p.1.1.1).length (IntTable.enc p.2).length p.1.2)) := by
    have hLG : PolyBounded (fun p => (encIn p).length) (fun p => (RatTable.enc p.1.1.1).length) :=
      PolyBounded.self.mono fun p =>
        (length_le_encProd_left RatTable.enc encUnary p.1.1).trans
          ((length_le_encProd_left encP encUnary p.1).trans
            (length_le_encProd_left encL1 IntTable.enc p))
    have hLT : PolyBounded (fun p => (encIn p).length) (fun p => (IntTable.enc p.2).length) :=
      PolyBounded.self.mono fun p => length_le_encProd_right encL1 IntTable.enc p
    have ht : PolyBounded (fun p => (encIn p).length) (fun p => p.1.2) :=
      PolyBounded.self.mono fun p => by
        simpa only [encUnary_apply, List.length_replicate] using
          (length_le_encProd_right encP encUnary p.1).trans
            (length_le_encProd_left encL1 IntTable.enc p)
    dsimp only [reduceRowSizeBound]; growth_poly
  refine (ComputableInPolyTime.foldlWith_spec
    (encP := encP) (encA := encUnary) (encB := IntTable.enc)
    (par := fun p => p.1.1) (list := fun p => (List.range (min p.1.2 p.1.1.2)).reverse)
    (init := fun p => p.2) (step := stepFn)
    (by polytime) (by polytime) (by polytime) (by polytime [stepFn])
    inv (fun p => ⟨rfl, rfl, fun _ => rfl, fun h => absurd rfl h,
      fun r c _ => IntTable.natAbs_entry_lt_two_pow_enc p.2 r c,
      fun c => by simpa using IntTable.natAbs_entry_lt_two_pow_enc p.2 p.1.1.2 c⟩)
    (fun p consumed acc j hpre hinv => ?_) hpoly
    (fun p consumed acc hpre hinv => ?_)).1
  · obtain ⟨hr, hc, _, _, hne_bd, hi_bd⟩ := hinv
    have hj_mem : j ∈ (List.range (min p.1.2 p.1.1.2)).reverse := hpre.subset (by simp)
    have hj_ne : j ≠ p.1.1.2 := by
      have := List.mem_range.1 (List.mem_reverse.1 hj_mem); omega
    obtain ⟨hr', hc', hwf', hne', hi'⟩ := reduceStepTable_entry_growth hj_ne hr hc hne_bd hi_bd
    exact ⟨hr', hc',
      fun h => absurd h (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
      fun _ => hwf', hne', by simpa only [List.length_append, List.length_singleton] using hi'⟩
  · obtain ⟨hr, hc, hnil, hcons, hne_bd, hi_bd⟩ := hinv
    by_cases h0 : consumed = []
    · rw [hnil h0]; exact le_max_left _ _
    · refine le_trans ?_ (le_max_right _ _)
      have hlen : consumed.length ≤ p.1.2 :=
        (hpre.length_le.trans_eq (by simp)).trans (Nat.min_le_left p.1.2 p.1.1.2)
      refine (IntTable.length_enc_le (hcons h0)
        (b := (IntTable.enc p.2).length + p.1.2 * reduceRowDelta p.1.1.1 p.2 + 1)
        fun r _ c _ => ?_).trans ?_
      · rw [length_encIntBin]
        refine Nat.add_le_add_right (Nat.size_le.2 ?_) 1
        by_cases hri : r = p.1.1.2
        · subst hri
          exact (hi_bd c).trans_le (Nat.pow_le_pow_right (by omega)
            (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) _))
        · exact (hne_bd r c hri).trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))
      · rw [hr, hc]
        have hrL := IntTable.numRows_le_length_enc p.2
        have hcL := IntTable.numCols_le_length_enc p.2
        dsimp only [reduceRowSizeBound, reduceRowDelta]
        gcongr

@[local fun_prop]
private theorem computableInPolyTime_reduceRowTable' {α : Type} {encIn : α ↪ List Bool}
    {G : α → RatTable} {i t : α → ℕ} {T : α → IntTable}
    (hG : ComputableInPolyTime G encIn RatTable.enc)
    (hi : ComputableInPolyTime i encIn encUnary)
    (ht : ComputableInPolyTime t encIn encUnary)
    (hT : ComputableInPolyTime T encIn IntTable.enc) :
    ComputableInPolyTime (fun a => reduceRowTable (G a) (i a) (t a) (T a)) encIn IntTable.enc := by
  have harg : ComputableInPolyTime (fun a => (((G a, i a), t a), T a)) encIn
      (encProd (encProd (encProd RatTable.enc encUnary) encUnary) IntTable.enc) := by
    polytime
  exact computableInPolyTime_reduceRowTable.comp harg

@[local fun_prop]
private theorem computableInPolyTime_lllStep :
    ComputableInPolyTime lllStep
      (encProd IntTable.enc encUnary) (encProd IntTable.enc encUnary) := by
  polytime [lllStep]

@[local fun_prop]
private theorem computableInPolyTime_tableSqNormSum :
    ComputableInPolyTime tableSqNormSum IntTable.enc encNat := by
  polytime [tableSqNormSum]

@[local fun_prop]
private theorem computableInPolyTime_lllFuel :
    ComputableInPolyTime lllFuel IntTable.enc encUnary := by
  have _ := Cslib.Circuits.Rational.detRows_polytime
  polytime [lllFuel, intTableValid, intTableIsSquareWF]

/-! ### 7. LLL bit-size invariant and polynomial-time certification -/

private theorem gramSchmidt_swap_of_gt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (b : Fin n → E) {i j l : Fin n} (hij : (j : ℕ) = i + 1) (hjl : j < l) :
    gramSchmidt ℝ (b ∘ Equiv.swap i j) l = gramSchmidt ℝ b l := by
  have hil : i < l := lt_trans (Fin.lt_def.2 (by omega)) hjl
  have hswap_lt : ∀ u : Fin n, u < l → Equiv.swap i j u < l := fun u hul => by
    by_cases hui : u = i
    · subst hui; simp [hjl]
    · by_cases huj : u = j
      · subst huj; simp [hil]
      · rwa [Equiv.swap_apply_of_ne_of_ne hui huj]
  have himg : (b ∘ Equiv.swap i j) '' Set.Iio l = b '' Set.Iio l := by
    ext x
    simp only [Set.mem_image, Set.mem_Iio, Function.comp_apply]
    exact ⟨fun ⟨u, hul, hx⟩ => ⟨Equiv.swap i j u, hswap_lt u hul, hx⟩,
      fun ⟨u, hul, hx⟩ => ⟨Equiv.swap i j u, hswap_lt u hul, by simp [hx]⟩⟩
  have hbl : (b ∘ Equiv.swap i j) l = b l := by
    simp [Equiv.swap_apply_of_ne_of_ne hil.ne' hjl.ne']
  symm
  refine eq_gramSchmidt_of_sub_mem_of_mem_orthogonal ?_ ?_
  · rw [himg, hbl]; exact gramSchmidt_sub_mem_span_Iio ℝ b l
  · rw [himg]; exact Cslib.ForMathlib.InnerProductSpace.gramSchmidt_mem_orthogonal_span_Iio ℝ b l

private theorem norm_sq_gramSchmidt_swap_succ_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (b : Fin n → E) {i j : Fin n} (hij : (j : ℕ) = i + 1) :
    ‖gramSchmidt ℝ (b ∘ Equiv.swap i j) j‖ ^ 2 ≤ ‖gramSchmidt ℝ b i‖ ^ 2 := by
  let b' := b ∘ Equiv.swap i j
  have hsub : b '' Set.Iio i ⊆ b' '' Set.Iio j := by
    rintro _ ⟨u, hui, rfl⟩
    have huj : u < j := lt_trans hui (Fin.lt_def.2 (by omega))
    exact ⟨u, huj, by simp [b', Equiv.swap_apply_of_ne_of_ne hui.ne huj.ne]⟩
  have hspan_le : Submodule.span ℝ (b '' Set.Iio i) ≤ Submodule.span ℝ (b' '' Set.Iio j) :=
    Submodule.span_mono hsub
  have hv_mem : gramSchmidt ℝ b i - gramSchmidt ℝ b' j ∈ Submodule.span ℝ (b' '' Set.Iio j) := by
    have h1 : gramSchmidt ℝ b i - b i ∈ Submodule.span ℝ (b' '' Set.Iio j) :=
      hspan_le (gramSchmidt_sub_mem_span_Iio ℝ b i)
    have h2 : gramSchmidt ℝ b' j - b i ∈ Submodule.span ℝ (b' '' Set.Iio j) := by
      have hbj : b' j = b i := by simp [b']
      simpa only [hbj] using gramSchmidt_sub_mem_span_Iio ℝ b' j
    simpa only [sub_sub_sub_cancel_right] using sub_mem h1 h2
  have horth : inner ℝ (gramSchmidt ℝ b' j) (gramSchmidt ℝ b i - gramSchmidt ℝ b' j) = 0 :=
    (Submodule.mem_orthogonal' _ _).1
      (Cslib.ForMathlib.InnerProductSpace.gramSchmidt_mem_orthogonal_span_Iio ℝ b' j) _ hv_mem
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (gramSchmidt ℝ b' j) (gramSchmidt ℝ b i - gramSchmidt ℝ b' j) horth
  rw [add_sub_cancel] at hpyth
  nlinarith [sq_nonneg ‖gramSchmidt ℝ b i - gramSchmidt ℝ b' j‖]

private theorem norm_sq_le_of_sizeReduced_at {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {b : Fin n → E} {M : ℝ}
    (hgs : ∀ j : Fin n, ‖gramSchmidt ℝ b j‖ ^ 2 ≤ M) {i : Fin n}
    (hsz : ∀ l : Fin n, l < i → |gramSchmidtCoeff ℝ b i l| ≤ 1 / 2) :
    ‖b i‖ ^ 2 ≤ (n : ℝ) * M := by
  have hM : 0 ≤ M := (sq_nonneg _).trans (hgs i)
  rw [Cslib.ForMathlib.InnerProductSpace.norm_sq_eq_gramSchmidt_add_sum b i]
  have hsum : ∑ l ∈ Finset.Iio i, gramSchmidtCoeff ℝ b i l ^ 2 * ‖gramSchmidt ℝ b l‖ ^ 2 ≤
      ((Finset.Iio i).card : ℝ) * M := by
    calc ∑ l ∈ Finset.Iio i, gramSchmidtCoeff ℝ b i l ^ 2 * ‖gramSchmidt ℝ b l‖ ^ 2
        ≤ ∑ _l ∈ Finset.Iio i, M := Finset.sum_le_sum fun l hl => by
          have hμ : gramSchmidtCoeff ℝ b i l ^ 2 ≤ 1 := by
            have := hsz l (Finset.mem_Iio.1 hl)
            nlinarith [sq_abs (gramSchmidtCoeff ℝ b i l), abs_nonneg (gramSchmidtCoeff ℝ b i l)]
          nlinarith [hgs l, sq_nonneg ‖gramSchmidt ℝ b l‖]
      _ = ((Finset.Iio i).card : ℝ) * M := by simp
  have hcard : (Finset.Iio i).card + 1 ≤ n := by
    have : (Finset.Iio i).card = i.val := by simp [Fin.card_Iio]
    have := i.isLt
    omega
  have hcardR : (1 : ℝ) + ((Finset.Iio i).card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show 1 + (Finset.Iio i).card ≤ n by omega)
  nlinarith [hgs i]

private theorem norm_sq_gramSchmidt_swap_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {b c : Fin n → E} {M : ℝ}
    (hgs : ∀ j : Fin n, ‖gramSchmidt ℝ b j‖ ^ 2 ≤ M)
    (hswap : IsSwapStep (3 / 4 : ℝ) b c) :
    ∀ j : Fin n, ‖gramSchmidt ℝ c j‖ ^ 2 ≤ M := by
  obtain ⟨i, j, hij, rfl, hlt⟩ := hswap.exists_norm_sq_lt
  intro l
  rcases lt_trichotomy l i with hl | rfl | hl
  · rw [gramSchmidt_swap_of_lt hij hl]; exact hgs l
  · linarith [hgs l, sq_nonneg ‖gramSchmidt ℝ b l‖]
  · rcases lt_trichotomy l j with hl' | rfl | hl'
    · exfalso; have := Fin.lt_def.1 hl; have := Fin.lt_def.1 hl'; omega
    · exact (norm_sq_gramSchmidt_swap_succ_le b hij).trans (hgs i)
    · rw [gramSchmidt_swap_of_gt b hij hl']; exact hgs l

private theorem one_le_norm_realRows {n : ℕ} {B : Vector (Vector ℤ n) n}
    (hli : LinearIndependent ℝ (realRows B)) (i : Fin n) :
    1 ≤ ‖realRows B i‖ := by
  have hne : realRows B i ≠ 0 := hli.ne_zero i
  have hsq : 1 ≤ ‖realRows B i‖ ^ 2 := by
    rw [norm_sq_realRows]
    have hpos : (0 : ℤ) < dotProduct (rows B i) (rows B i) := by
      have hnn : 0 ≤ dotProduct (rows B i) (rows B i) :=
        Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      refine lt_of_le_of_ne hnn fun h0 => hne ?_
      have hnorm0 : ‖realRows B i‖ ^ 2 = 0 := by rw [norm_sq_realRows, ← h0]; simp
      exact norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 hnorm0)
    exact_mod_cast (Int.add_one_le_iff.2 hpos)
  nlinarith [norm_nonneg (realRows B i)]

private theorem norm_reduceStep_case1_le {n M₀ : ℕ} {B : Vector (Vector ℤ n) n}
    (hM₀ : 1 ≤ M₀) (hli : LinearIndependent ℝ (realRows B))
    (hgs : ∀ j : Fin n, ‖gramSchmidt ℝ (realRows B) j‖ ^ 2 ≤ (M₀ : ℝ))
    {k : ℕ} (hk : k < n) (hk0 : 0 < k)
    (hprev : ‖realRows B ⟨k - 1, by omega⟩‖ ^ 2 ≤ ((n * M₀ : ℕ) : ℝ)) :
    let B₁ := reduceStep (gramSchmidtRows B) B ⟨k, hk⟩ ⟨k - 1, by omega⟩
    ‖realRows B₁ ⟨k, hk⟩‖ ≤
      ((3 * n * M₀ ^ (n + 1) : ℕ) : ℝ) * ‖realRows B ⟨k, hk⟩‖ := by
  intro B₁
  let idxK : Fin n := ⟨k, hk⟩
  let idxP : Fin n := ⟨k - 1, by omega⟩
  have hG := isGramSchmidtRows_gramSchmidtRows B
  have hrow : realRows B₁ idxK =
      realRows B idxK -
        (round (gsCoeff (gramSchmidtRows B) B idxK idxP) : ℝ) • realRows B idxP := by
    dsimp only [B₁]
    rw [reduceStep_eq, realRows_subRow, Function.update_self, Int.cast_smul_eq_zsmul]
  have hgs_pos : 0 < ‖gramSchmidt ℝ (realRows B) idxP‖ :=
    norm_pos_iff.2 (gramSchmidt_ne_zero idxP hli)
  have hd_ge : (1 : ℝ) ≤ gramPrefixDet (realRows B) k :=
    one_le_gramPrefixDet hli (hasIntegralGram_realRows B) hk.le
  have hd_succ : gramPrefixDet (realRows B) k =
      gramPrefixDet (realRows B) (k - 1) * ‖gramSchmidt ℝ (realRows B) idxP‖ ^ 2 := by
    simpa only [idxP, Nat.sub_add_cancel hk0] using gramPrefixDet_succ (realRows B) idxP
  have hd_prev : gramPrefixDet (realRows B) (k - 1) ≤ (M₀ : ℝ) ^ n := by
    have h1 : gramPrefixDet (realRows B) (k - 1) ≤
        ∏ _j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < k - 1), (M₀ : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun j _ => hgs j
    rw [Finset.prod_const, Fin.card_filter_val_lt, min_eq_right (by omega)] at h1
    exact h1.trans (pow_le_pow_right₀ (by exact_mod_cast hM₀) (by omega))
  have hinv_le : 1 / ‖gramSchmidt ℝ (realRows B) idxP‖ ≤ (M₀ : ℝ) ^ n := by
    have h1 : 1 ≤ (M₀ : ℝ) ^ n * ‖gramSchmidt ℝ (realRows B) idxP‖ ^ 2 := by
      rw [hd_succ] at hd_ge; nlinarith [sq_nonneg ‖gramSchmidt ℝ (realRows B) idxP‖]
    have h2 : (1 / ‖gramSchmidt ℝ (realRows B) idxP‖) ^ 2 ≤ ((M₀ : ℝ) ^ n) ^ 2 := by
      rw [div_pow, one_pow, div_le_iff₀ (pow_pos hgs_pos 2)]
      nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ M₀ by exact_mod_cast hM₀) (n := n)]
    nlinarith [div_nonneg zero_le_one hgs_pos.le, pow_nonneg (show (0 : ℝ) ≤ M₀ by positivity) n]
  have hmu : |gramSchmidtCoeff ℝ (realRows B) idxK idxP| ≤
      (M₀ : ℝ) ^ n * ‖realRows B idxK‖ := by
    rw [gramSchmidtCoeff, RCLike.ofReal_real_eq_id, id_eq, abs_div,
      abs_of_pos (pow_pos hgs_pos 2)]
    have hcs := norm_inner_le_norm (𝕜 := ℝ) (gramSchmidt ℝ (realRows B) idxP) (realRows B idxK)
    rw [Real.norm_eq_abs] at hcs
    calc _ ≤ (‖gramSchmidt ℝ (realRows B) idxP‖ * ‖realRows B idxK‖) /
            ‖gramSchmidt ℝ (realRows B) idxP‖ ^ 2 := by gcongr
      _ = (1 / ‖gramSchmidt ℝ (realRows B) idxP‖) * ‖realRows B idxK‖ := by field_simp
      _ ≤ (M₀ : ℝ) ^ n * ‖realRows B idxK‖ := by gcongr
  have hrnd : |(round (gsCoeff (gramSchmidtRows B) B idxK idxP) : ℝ)| ≤
      (M₀ : ℝ) ^ n * ‖realRows B idxK‖ + 1 := by
    have hcast := hG.cast_gsCoeff idxK idxP
    have h1 := abs_round_le_add_one (gramSchmidtCoeff ℝ (realRows B) idxK idxP)
    rw [← hcast, Rat.round_cast (α := ℝ)] at h1
    linarith [hcast.symm ▸ hmu]
  have hprev_norm : ‖realRows B idxP‖ ≤ ((n * M₀ : ℕ) : ℝ) := by
    have h1 : 1 ≤ n * M₀ := Nat.mul_pos (by omega) hM₀
    have hnn := norm_nonneg (realRows B idxP)
    cast_nlinarith only [h1, hnn, hprev]
  have hbk1 : 1 ≤ ‖realRows B idxK‖ := one_le_norm_realRows hli idxK
  have htri : ‖realRows B₁ idxK‖ ≤
      ‖realRows B idxK‖ + ((M₀ : ℝ) ^ n * ‖realRows B idxK‖ + 1) * ((n * M₀ : ℕ) : ℝ) := by
    have hprod := mul_le_mul hrnd hprev_norm (norm_nonneg _) (by positivity)
    rw [hrow]
    exact (norm_sub_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs]; linarith)
  refine htri.trans ?_
  push_cast
  have h1le_nM : (1 : ℝ) ≤ (n : ℝ) * ((M₀ : ℝ) ^ n * (M₀ : ℝ)) := by
    rw [← pow_succ]; exact_mod_cast Nat.mul_pos (by omega : 0 < n) (Nat.pow_pos hM₀)
  have h2 : (n : ℝ) * (M₀ : ℝ) ≤ (n : ℝ) * ((M₀ : ℝ) ^ n * (M₀ : ℝ)) := by
    rw [← pow_succ]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_self_pow (Nat.succ_ne_zero n) M₀)
      (by positivity)
  rw [pow_succ]
  nlinarith [h1le_nM, h2, hbk1, show (0 : ℝ) ≤ (n : ℝ) * ((M₀ : ℝ) ^ n * (M₀ : ℝ)) by positivity]

/-- Step-by-step mathematical and bit-size invariant for `lllStep` on a nonsingular `n × n`
integer table with initial squared-norm sum bound `M₀ ≥ 1`. -/
private def LLLStateInv (n M₀ : ℕ) (st : IntTable × ℕ) : Prop :=
  ∃ B : Vector (Vector ℤ n) n,
    Represents st.1 B ∧
    st.2 ≤ n ∧
    LinearIndependent ℝ (realRows B) ∧
    PrefixReduced (3 / 4 : ℝ) (realRows B) st.2 ∧
    (∀ j : Fin n, ‖gramSchmidt ℝ (realRows B) j‖ ^ 2 ≤ (M₀ : ℝ)) ∧
    (∀ i : Fin n, i.val ≠ st.2 → ‖realRows B i‖ ^ 2 ≤ ((n * M₀ : ℕ) : ℝ)) ∧
    (∀ hk : st.2 < n,
      ‖realRows B ⟨st.2, hk⟩‖ ≤ ((3 * n * M₀ ^ (n + 1) : ℕ) : ℝ) ^ (n - st.2))

private theorem norm_le_lllBound_of_sq {n M₀ m : ℕ} {v : EuclideanSpace ℝ (Fin n)}
    (hn : 0 < n) (hM₀ : 1 ≤ M₀) (hm : 1 ≤ m) (hv : ‖v‖ ^ 2 ≤ ((n * M₀ : ℕ) : ℝ)) :
    ‖v‖ ≤ ((3 * n * M₀ ^ (n + 1) : ℕ) : ℝ) ^ m := by
  have h1 : (1 : ℝ) ≤ ((n * M₀ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn hM₀
  have hv1 : ‖v‖ ≤ ((n * M₀ : ℕ) : ℝ) := by nlinarith [norm_nonneg v]
  have hC_ge : ((n * M₀ : ℕ) : ℝ) ≤ ((3 * n * M₀ ^ (n + 1) : ℕ) : ℝ) := by
    have : n * M₀ ≤ 3 * n * M₀ ^ (n + 1) :=
      (Nat.mul_le_mul_right M₀ (by omega : n ≤ 3 * n)).trans
        (Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero n) M₀))
    exact_mod_cast this
  exact hv1.trans (hC_ge.trans (le_self_pow₀ (h1.trans hC_ge) (by omega)))

private theorem lllStateInv_case2 {n M₀ k : ℕ} (hM₀ : 1 ≤ M₀) {T : IntTable}
    {B : Vector (Vector ℤ n) n} (hrep : Represents T B) (hk : k < n) (hk0 : 0 < k)
    (hli : LinearIndependent ℝ (realRows B)) (hpre : PrefixReduced (3 / 4 : ℝ) (realRows B) k)
    (hgs : ∀ j : Fin n, ‖gramSchmidt ℝ (realRows B) j‖ ^ 2 ≤ (M₀ : ℝ))
    (hother : ∀ i : Fin n, i.val ≠ k → ‖realRows B i‖ ^ 2 ≤ ((n * M₀ : ℕ) : ℝ))
    (hex : exchangeCondQ (3 / 4) (gramSchmidtRows B)
      (reduceStep (gramSchmidtRows B) B ⟨k, hk⟩ ⟨k - 1, by omega⟩)
      ⟨k - 1, by omega⟩ ⟨k, hk⟩) :
    let G := gramSchmidtIntTable T
    let T₁ := reduceStepTable G T k (k - 1)
    LLLStateInv n M₀ (reduceRowTable G k (k - 1) T₁, k + 1) := by
  have hG_eq := gramSchmidtIntTable_entry_eq hrep
  have hrep₁ := reduceStepTable_represents hrep hG_eq ⟨k, hk⟩ ⟨k - 1, by omega⟩
  have hq : ((3 / 4 : ℚ) : ℝ) = 3 / 4 := by norm_num
  obtain ⟨hgs', -, hli', hpre', hrows⟩ := lllCase2_spec hk hk0 hli (hq.symm ▸ hpre) hex
  rw [hq] at hpre'
  set B' := reduceRow (gramSchmidtRows B) ⟨k, hk⟩ (k - 1)
    (reduceStep (gramSchmidtRows B) B ⟨k, hk⟩ ⟨k - 1, by omega⟩)
  have hgs_eq : ∀ j : Fin n, ‖gramSchmidt ℝ (realRows B') j‖ ^ 2 ≤ (M₀ : ℝ) := by
    simpa only [hgs'] using hgs
  have hall' : ∀ i : Fin n, ‖realRows B' i‖ ^ 2 ≤ ((n * M₀ : ℕ) : ℝ) := by
    intro i
    by_cases hik : i.val < k + 1
    · simpa only [Nat.cast_mul] using
        norm_sq_le_of_sizeReduced_at hgs_eq (fun l hl => hpre'.1 i l hik hl)
    · have hne : i ≠ ⟨k, hk⟩ := fun heq => hik (by rw [heq]; simp)
      rw [realRows_eq_intToEuclidean, hrows i hne, ← realRows_eq_intToEuclidean]
      exact hother i (fun heq => hik (by omega))
  exact ⟨B', reduceRowTable_represents hG_eq ⟨k, hk⟩ (k - 1) (Nat.sub_le k 1) hrep₁,
    by omega, hli', hpre', hgs_eq, fun i _ => hall' i,
    fun hk' => norm_le_lllBound_of_sq (by omega) hM₀ (by omega) (hall' ⟨k + 1, hk'⟩)⟩

private theorem lllStateInv_case1 {n M₀ k : ℕ} (hM₀ : 1 ≤ M₀) {T : IntTable}
    {B : Vector (Vector ℤ n) n} (hrep : Represents T B) (hk : k < n) (hk0 : 0 < k)
    (hli : LinearIndependent ℝ (realRows B)) (hpre : PrefixReduced (3 / 4 : ℝ) (realRows B) k)
    (hgs : ∀ j : Fin n, ‖gramSchmidt ℝ (realRows B) j‖ ^ 2 ≤ (M₀ : ℝ))
    (hother : ∀ i : Fin n, i.val ≠ k → ‖realRows B i‖ ^ 2 ≤ ((n * M₀ : ℕ) : ℝ))
    (hcur : ‖realRows B ⟨k, hk⟩‖ ≤ ((3 * n * M₀ ^ (n + 1) : ℕ) : ℝ) ^ (n - k))
    (hnot : ¬ exchangeCondQ (3 / 4) (gramSchmidtRows B)
      (reduceStep (gramSchmidtRows B) B ⟨k, hk⟩ ⟨k - 1, by omega⟩)
      ⟨k - 1, by omega⟩ ⟨k, hk⟩) :
    let G := gramSchmidtIntTable T
    let T₁ := reduceStepTable G T k (k - 1)
    LLLStateInv n M₀ (swapRowsTable T₁ (k - 1) k, k - 1) := by
  have hG_eq := gramSchmidtIntTable_entry_eq hrep
  have hk1 : (⟨k - 1, by omega⟩ : Fin n) < ⟨k, hk⟩ := Fin.mk_lt_mk.2 (by omega)
  have hrep₁ := reduceStepTable_represents hrep hG_eq ⟨k, hk⟩ ⟨k - 1, by omega⟩
  have hq : ((3 / 4 : ℚ) : ℝ) = 3 / 4 := by norm_num
  obtain ⟨hstep, hswap, hli', hpre'⟩ := lllCase1_spec hk hk0 hli (hq.symm ▸ hpre) hnot
  rw [hq] at hswap hpre'
  set B₁ := reduceStep (gramSchmidtRows B) B ⟨k, hk⟩ ⟨k - 1, by omega⟩
  set B' := swapRows B₁ ⟨k - 1, by omega⟩ ⟨k, hk⟩
  have hgs₁ : ∀ j : Fin n, ‖gramSchmidt ℝ (realRows B₁) j‖ ^ 2 ≤ (M₀ : ℝ) := by
    simpa only [hstep.gramSchmidt_eq] using hgs
  have hother' : ∀ i : Fin n, i.val ≠ k - 1 → ‖realRows B' i‖ ^ 2 ≤ ((n * M₀ : ℕ) : ℝ) := by
    intro i hine
    by_cases hik : i = ⟨k, hk⟩
    · subst hik
      rw [realRows_swapRows, Function.comp_apply, Equiv.swap_apply_right,
        realRows_eq_intToEuclidean, rows_reduceStep_of_ne _ _ hk1.ne, ← realRows_eq_intToEuclidean]
      exact hother ⟨k - 1, by omega⟩ (by simp; omega)
    · have hne1 : i ≠ ⟨k - 1, by omega⟩ := fun h => hine (congrArg Fin.val h)
      rw [realRows_swapRows, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne1 hik,
        realRows_eq_intToEuclidean, rows_reduceStep_of_ne _ _ hik, ← realRows_eq_intToEuclidean]
      exact hother i (fun h => hik (Fin.ext h))
  have hcur' : ∀ hk' : k - 1 < n,
      ‖realRows B' ⟨k - 1, hk'⟩‖ ≤ ((3 * n * M₀ ^ (n + 1) : ℕ) : ℝ) ^ (n - (k - 1)) := by
    intro hk'
    rw [realRows_swapRows, Function.comp_apply,
      show (⟨k - 1, hk'⟩ : Fin n) = ⟨k - 1, by omega⟩ from Fin.ext rfl, Equiv.swap_apply_left,
      show n - (k - 1) = (n - k) + 1 by omega, pow_succ']
    exact (norm_reduceStep_case1_le hM₀ hli hgs hk hk0
      (hother ⟨k - 1, by omega⟩ (by simp; omega))).trans
      (mul_le_mul_of_nonneg_left hcur (by positivity))
  exact ⟨B', swapRowsTable_represents hrep₁ ⟨k - 1, by omega⟩ ⟨k, hk⟩, by omega,
    hli', hpre', norm_sq_gramSchmidt_swap_le hgs₁ hswap, hother', hcur'⟩

private theorem lllStateInv_step {n M₀ : ℕ} (hM₀ : 1 ≤ M₀) {st : IntTable × ℕ}
    (hinv : LLLStateInv n M₀ st) : LLLStateInv n M₀ (lllStep st) := by
  obtain ⟨B, hrep, hk_le, hli, hpre, hgs, hother, hcur⟩ := hinv
  rcases st with ⟨T, k⟩
  dsimp only at hrep hk_le hpre hother hcur
  rw [lllStep]; dsimp only; rw [hrep.1]
  by_cases hk : k < n
  · simp only [hk, ↓reduceIte]
    by_cases h0 : k = 0
    · subst h0
      simp only [↓reduceIte]
      refine ⟨B, hrep, by omega, hli, PrefixReduced.one _ _, hgs, fun i _ => ?_,
        fun hk1 => norm_le_lllBound_of_sq (by omega) hM₀ (by omega) (hother ⟨1, hk1⟩ (by simp))⟩
      by_cases hi0 : i.val = 0
      · simpa only [Nat.cast_mul] using norm_sq_le_of_sizeReduced_at hgs
          fun l hl => absurd (Fin.lt_def.1 hl) (by omega)
      · exact hother i hi0
    · simp only [h0, ↓reduceIte]
      have hG_eq := gramSchmidtIntTable_entry_eq hrep
      have hrep₁ := reduceStepTable_represents hrep hG_eq ⟨k, hk⟩ ⟨k - 1, by omega⟩
      rw [exchangeCondTable_eq hrep₁ hG_eq ⟨k - 1, by omega⟩ ⟨k, hk⟩]
      by_cases hex : exchangeCondQ (3 / 4) (gramSchmidtRows B)
          (reduceStep (gramSchmidtRows B) B ⟨k, hk⟩ ⟨k - 1, by omega⟩) ⟨k - 1, by omega⟩ ⟨k, hk⟩
      · rw [decide_eq_true hex, ite_eq_left rfl]
        exact lllStateInv_case2 hM₀ hrep hk (by omega) hli hpre hgs hother hex
      · rw [decide_eq_false hex, ite_eq_right (by decide)]
        exact lllStateInv_case1 hM₀ hrep hk (by omega) hli hpre hgs hother (hcur hk) hex
  · simp only [hk, ↓reduceIte]
    exact ⟨B, hrep, hk_le, hli, hpre, hgs, hother, hcur⟩

private def lllStateSizeBound (L : ℕ) : ℕ :=
  let b := L * (4 * L * L + 6 * L + 3) + 1
  2 * (2 * L + 1 + (2 * L + 1 + L * (2 * (L * (2 * (b + 1) + 1)) + 1))) + 1 + L

private theorem length_enc_of_lllStateInv {T₀ : IntTable} {n M₀ : ℕ} {st : IntTable × ℕ}
    (hn : n ≤ (IntTable.enc T₀).length) (hM₀_pos : 1 ≤ M₀)
    (hM₀ : M₀ ≤ 2 ^ (4 * (IntTable.enc T₀).length))
    (hinv : LLLStateInv n M₀ st) :
    (encProd IntTable.enc encUnary st).length ≤ lllStateSizeBound (IntTable.enc T₀).length := by
  set L := (IntTable.enc T₀).length
  obtain ⟨B, hrep, hk_le, -, -, -, hother, hcur⟩ := hinv
  have hb_exp : (3 * n * M₀ ^ (n + 1)) ^ n < 2 ^ (L * (4 * L * L + 6 * L + 3) + 1) := by
    have h1 : 3 * n * M₀ ^ (n + 1) ≤ 2 ^ (4 * L * L + 6 * L + 3) := by
      have hMpow : M₀ ^ (n + 1) ≤ 2 ^ (4 * L * (L + 1)) :=
        ((Nat.pow_le_pow_left hM₀ _).trans_eq (pow_mul _ _ _).symm).trans
          (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (Nat.add_le_add_right hn 1)))
      have h3n : 3 * n ≤ 2 ^ (2 * L + 3) := by nat_log
      exact (Nat.mul_le_mul h3n hMpow).trans_eq (by rw [← pow_add]; congr 1; ring)
    exact ((Nat.pow_le_pow_left h1 _).trans_eq (by rw [← pow_mul, mul_comm])).trans_lt
      ((Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ hn)).trans_lt
        (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)))
  have hent : ∀ i < st.1.numRows, ∀ j < st.1.numCols,
      (encIntBin (st.1.entry i j)).length ≤ L * (4 * L * L + 6 * L + 3) + 1 + 1 := by
    intro i hi j hj
    have hi' : i < n := hrep.1 ▸ hi
    have hj' : j < n := hrep.2.1 ▸ hj
    have hnorm_le : ((st.1.entry i j).natAbs : ℝ) ≤ ‖realRows B ⟨i, hi'⟩‖ := by
      have hcoord : (realRows B ⟨i, hi'⟩) ⟨j, hj'⟩ = (st.1.entry i j : ℝ) := by
        rw [realRows_eq_intToEuclidean, intToEuclidean_apply, rows_apply,
          ← hrep.2.2.2 ⟨i, hi'⟩ ⟨j, hj'⟩]
      have h := PiLp.norm_apply_le (realRows B ⟨i, hi'⟩) ⟨j, hj'⟩
      rw [hcoord, Real.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at h
      exact h
    have hrow_le : ‖realRows B ⟨i, hi'⟩‖ ≤ ((3 * n * M₀ ^ (n + 1) : ℕ) : ℝ) ^ n := by
      by_cases his : i = st.2
      · have hstlt : st.2 < n := his ▸ hi'
        rw [show (⟨i, hi'⟩ : Fin n) = ⟨st.2, hstlt⟩ from Fin.ext his]
        exact (hcur hstlt).trans (pow_le_pow_right₀
          (by exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.pow_pos hM₀_pos))
          (Nat.sub_le n st.2))
      · exact norm_le_lllBound_of_sq (by omega) hM₀_pos (by omega) (hother ⟨i, hi'⟩ his)
    have hnat : (st.1.entry i j).natAbs ≤ (3 * n * M₀ ^ (n + 1)) ^ n := by
      exact_mod_cast (by simpa only [Nat.cast_pow] using hnorm_le.trans hrow_le :
        ((st.1.entry i j).natAbs : ℝ) ≤ (((3 * n * M₀ ^ (n + 1)) ^ n : ℕ) : ℝ))
    rw [length_encIntBin]
    exact Nat.add_le_add_right (Nat.size_le.2 (hnat.trans_lt hb_exp)) 1
  have hT_enc := IntTable.length_enc_le hrep.2.2.1 hent
  rw [hrep.1, hrep.2.1] at hT_enc
  rw [length_encProd, encUnary_apply, List.length_replicate]
  dsimp only [lllStateSizeBound]
  refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ?_) 1) (hk_le.trans hn)
  exact hT_enc.trans (by gcongr)

private theorem lllStateInv_init_of_valid {T₀ : IntTable} (hval : intTableValid T₀ = true) :
    let n := T₀.numRows
    let B₀ : Vector (Vector ℤ n) n :=
      Vector.ofFn fun i => Vector.ofFn fun j => T₀.entry i.val j.val
    let M₀ := max 1 (sqNormSum B₀)
    1 ≤ M₀ ∧ M₀ ≤ 2 ^ (4 * (IntTable.enc T₀).length) ∧ LLLStateInv n M₀ (T₀, 0) := by
  intro n B₀ M₀
  obtain ⟨hsq, hwf, hdet⟩ := (intTableValid_eq_true_iff T₀).1 hval
  have hrep : Represents T₀ B₀ :=
    ⟨rfl, hsq.symm, hwf, fun i j => by simp [B₀]⟩
  have hli : LinearIndependent ℝ (realRows B₀) :=
    (linearIndependent_realRows_iff_det_ne_zero B₀).2 (by rwa [← detRows_eq_vecToMatrix_det hrep])
  have hM₀_le : M₀ ≤ 2 ^ (4 * (IntTable.enc T₀).length) := by
    have hsum : sqNormSum B₀ ≤ n * (n * 2 ^ (2 * (IntTable.enc T₀).length)) := by
      have hrow_le : ∀ i : Fin n, dotProduct (rows B₀ i) (rows B₀ i) ≤
          ((n * 2 ^ (2 * (IntTable.enc T₀).length) : ℕ) : ℤ) := by
        intro i
        have h1 : ‖realRows B₀ i‖ ^ 2 ≤ ((n * 2 ^ (2 * (IntTable.enc T₀).length) : ℕ) : ℝ) := by
          have := intTable_rowSqNorm_le T₀ i
          rw [← hsq] at this
          have hvec : realRows B₀ i = intToEuclidean fun k : Fin n => T₀.entry i.val k.val := by
            rw [realRows_eq_intToEuclidean]
            exact congrArg intToEuclidean
              (funext fun j => (rows_apply B₀ i j).trans (hrep.2.2.2 i j).symm)
          rwa [hvec]
        rw [norm_sq_realRows] at h1
        exact_mod_cast h1
      have htot : ∑ i : Fin n, dotProduct (rows B₀ i) (rows B₀ i) ≤
          ((n * (n * 2 ^ (2 * (IntTable.enc T₀).length)) : ℕ) : ℤ) := by
        calc ∑ i : Fin n, dotProduct (rows B₀ i) (rows B₀ i)
            ≤ ∑ _i : Fin n, ((n * 2 ^ (2 * (IntTable.enc T₀).length) : ℕ) : ℤ) :=
              Finset.sum_le_sum fun i _ => hrow_le i
          _ = ((n * (n * 2 ^ (2 * (IntTable.enc T₀).length)) : ℕ) : ℤ) := by simp
      rw [sqNormSum_eq]
      exact Int.toNat_le.2 htot
    have hnL : n ≤ (IntTable.enc T₀).length := IntTable.numRows_le_length_enc T₀
    have hpow : n * (n * 2 ^ (2 * (IntTable.enc T₀).length)) ≤
        2 ^ (4 * (IntTable.enc T₀).length) := by nat_log
    exact max_le (Nat.one_le_two_pow) (hsum.trans hpow)
  have hrowM : ∀ i : Fin n, ‖realRows B₀ i‖ ^ 2 ≤ (M₀ : ℝ) := fun i =>
    (norm_sq_realRows_le B₀ i).trans (by exact_mod_cast le_max_right 1 (sqNormSum B₀))
  have hrow_nM : ∀ i : Fin n, ‖realRows B₀ i‖ ^ 2 ≤ ((n * M₀ : ℕ) : ℝ) := fun i =>
    (hrowM i).trans (by
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 => by have := i.isLt; omega)
      exact_mod_cast Nat.le_mul_of_pos_left M₀ hn1)
  refine ⟨le_max_left _ _, hM₀_le, B₀, hrep, Nat.zero_le n, hli, PrefixReduced.zero _ _,
    fun j => (pow_le_pow_left₀ (norm_nonneg _) (norm_gramSchmidt_le ℝ _ j) 2).trans (hrowM j),
    fun i _ => hrow_nM i, fun hk0 => ?_⟩
  simpa only [Nat.sub_zero] using
    norm_le_lllBound_of_sq (by omega) (le_max_left _ _) (by omega) (hrow_nM ⟨0, hk0⟩)

/-- `lllIntTable` is unconditionally computable in deterministic polynomial time on multi-tape
Turing machines under `IntTable.enc`. -/
@[fun_prop]
theorem computableInPolyTime_lllIntTable :
    ComputableInPolyTime lllIntTable IntTable.enc IntTable.enc := by
  unfold lllIntTable
  let inv : IntTable → ℕ → (IntTable × ℕ) → Prop := fun T₀ _ st =>
    (intTableValid T₀ = true →
      let B₀ : Vector (Vector ℤ T₀.numRows) T₀.numRows :=
        Vector.ofFn fun i => Vector.ofFn fun j => T₀.entry i.val j.val
      LLLStateInv T₀.numRows (max 1 (sqNormSum B₀)) st) ∧
    (intTableValid T₀ = false → st = (T₀, 0))
  have hpoly : PolyBounded (fun T₀ : IntTable => (IntTable.enc T₀).length)
      (fun T₀ => max (2 * (IntTable.enc T₀).length + 1)
        (lllStateSizeBound (IntTable.enc T₀).length)) := by
    dsimp only [lllStateSizeBound]; growth_poly
  have hiter := (ComputableInPolyTime.iterate_spec
    (encIn := IntTable.enc) (encState := encProd IntTable.enc encUnary)
    (count := lllFuel) (init := fun T => (T, 0)) (step := lllStep)
    computableInPolyTime_lllFuel (by polytime) computableInPolyTime_lllStep
    inv (fun T₀ => ⟨fun hval => (lllStateInv_init_of_valid hval).2.2, fun _ => rfl⟩)
    (fun T₀ i st hi hinv => ?_) hpoly (fun T₀ _ st _ hinv => ?_)).1
  · exact (ComputableInPolyTime.fst IntTable.enc encUnary).comp hiter
  · have hval : intTableValid T₀ = true := by
      cases hv : intTableValid T₀
      · simp [lllFuel, hv] at hi
      · rfl
    exact ⟨fun _ => lllStateInv_step (lllStateInv_init_of_valid hval).1 (hinv.1 hval),
      fun hf => absurd hval (by rw [hf]; decide)⟩
  · cases hv : intTableValid T₀
    · rw [hinv.2 hv, length_encProd, encUnary_apply, List.length_replicate, add_zero]
      exact le_max_left _ _
    · have hinit := lllStateInv_init_of_valid hv
      exact (length_enc_of_lllStateInv (IntTable.numRows_le_length_enc T₀) hinit.1
        hinit.2.1 (hinv.1 hv)).trans (le_max_right _ _)

/-- `lllIntTableCols` is unconditionally computable in deterministic polynomial time on multi-tape
Turing machines under `IntTable.enc`. -/
@[fun_prop]
theorem computableInPolyTime_lllIntTableCols :
    ComputableInPolyTime lllIntTableCols IntTable.enc IntTable.enc := by
  have _ := Cslib.Circuits.Rational.detRows_polytime
  polytime [lllIntTableCols, intTableValid, intTableIsSquareWF]

/-! ### 8. Checked concrete witnesses -/

private theorem gramSchmidtIntTable_two (a b c d : ℤ) :
    let T : IntTable := ⟨2, 2, [[a, b], [c, d]]⟩
    let μ : ℚ := ((a : ℚ) * c + (b : ℚ) * d) / ((a : ℚ) * a + (b : ℚ) * b)
    gramSchmidtIntTable T =
      ⟨2, 2, [[(a : ℚ), (b : ℚ)], [(c : ℚ) - μ * a, (d : ℚ) - μ * b]]⟩ := by
  simp [gramSchmidtIntTable, gsStep, projCoeffList, RowTable.entry, List.range_succ]

private theorem lllIntTable_sheared_example :
    lllIntTable (RowTable.ofMatrix (![![10, 1], ![7, 1]] : Matrix (Fin 2) (Fin 2) ℤ)) =
      RowTable.ofMatrix (![![1, 1], ![-2, 1]] : Matrix (Fin 2) (Fin 2) ℤ) := by
  let B : Matrix (Fin 2) (Fin 2) ℤ := ![![10, 1], ![7, 1]]
  let T₀ : IntTable := ⟨2, 2, [[10, 1], [7, 1]]⟩
  let T₁ : IntTable := ⟨2, 2, [[-3, 0], [10, 1]]⟩
  let T₂ : IntTable := ⟨2, 2, [[1, 1], [-3, 0]]⟩
  let T₃ : IntTable := ⟨2, 2, [[1, 1], [-2, 1]]⟩
  have hT₀ : RowTable.ofMatrix B = T₀ := rfl
  have hT₃ : RowTable.ofMatrix (![![1, 1], ![-2, 1]] : Matrix (Fin 2) (Fin 2) ℤ) = T₃ := rfl
  have hvalid : intTableValid T₀ = true := rfl
  have hsq : tableSqNormSum (RowTable.ofMatrix B) = 151 := by
    rw [tableSqNormSum_eq (represents_ofMatrix B), sqNormSum_eq]
    simp [B, matrixToVec, dotProduct, Fin.sum_univ_two]
  have hsz : (151 : ℕ).size = 8 := by
    rw [Nat.size_eq_log_two_add_one (by decide),
      show Nat.log 2 151 = 7 from (Nat.log_eq_iff (by decide)).2 (by decide)]
  have hfuel : lllFuel T₀ = 46 + 6 := by
    rw [← hT₀] at hvalid ⊢
    simp only [lllFuel, hvalid, ↓reduceIte, RowTable.numRows_ofMatrix, hsq, hsz]
  have hs1 : lllStep (T₀, 0) = (T₀, 1) := rfl
  have hs2 : lllStep (T₀, 1) = (T₁, 0) := by
    simp [lllStep, T₀, T₁, gramSchmidtIntTable_two, reduceStepTable, gsCoeffTable, subRowTable,
      swapRowsTable, exchangeCondTable, projCoeffList, tabulateTable, RowTable.entry,
      List.range_succ, round_eq]
    norm_num
  have hs3 : lllStep (T₁, 0) = (T₁, 1) := rfl
  have hs4 : lllStep (T₁, 1) = (T₂, 0) := by
    simp [lllStep, T₁, T₂, gramSchmidtIntTable_two, reduceStepTable, gsCoeffTable, subRowTable,
      swapRowsTable, exchangeCondTable, projCoeffList, tabulateTable, RowTable.entry,
      List.range_succ, round_eq]
    norm_num
  have hs5 : lllStep (T₂, 0) = (T₂, 1) := rfl
  have hs6 : lllStep (T₂, 1) = (T₃, 2) := by
    simp [lllStep, T₂, T₃, gramSchmidtIntTable_two, reduceStepTable, reduceRowTable, gsCoeffTable,
      subRowTable, exchangeCondTable, projCoeffList, tabulateTable, RowTable.entry,
      List.range_succ, round_eq]
    norm_num
  have hsteps : lllStep^[6] (T₀, 0) = (T₃, 2) := by
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, hs1, hs2, hs3, hs4, hs5,
      hs6]
  have hge : ¬ (2 : ℕ) < T₃.numRows := by simp [T₃]
  rw [hT₀, hT₃, lllIntTable, hfuel, Function.iterate_add_apply, hsteps, lllStep_iterate_of_ge hge]

/-- A sheared `2 × 2` integer basis of determinant `3` strictly shortened by `lllIntTable`,
yielding a `3/4`-reduced basis with the exact same `ℤ`-row-span. -/
private example :
    let B : Matrix (Fin 2) (Fin 2) ℤ := ![![10, 1], ![7, 1]]
    let T' := lllIntTable (RowTable.ofMatrix B)
    T' = RowTable.ofMatrix ![![1, 1], ![-2, 1]] ∧
      ∃ B' : Matrix (Fin 2) (Fin 2) ℤ,
        T' = RowTable.ofMatrix B' ∧
        |B'.det| = 3 ∧
        Submodule.span ℤ (Set.range fun i => intToEuclidean (B' i)) =
          Submodule.span ℤ (Set.range fun i => intToEuclidean (B i)) ∧
        IsReduced (3 / 4) (fun i => intToEuclidean (B' i)) := by
  let B : Matrix (Fin 2) (Fin 2) ℤ := ![![10, 1], ![7, 1]]
  have hdet : B.det = 3 := by decide
  obtain ⟨B', hB'eq, hB'abs, -, hB'span, hB'red, -⟩ :=
    lllIntTable_ofMatrix_spec B (by rw [hdet]; decide)
  refine ⟨lllIntTable_sheared_example, B', hB'eq, ?_, hB'span, hB'red⟩
  rw [hB'abs, hdet]; norm_num

/-- Column-basis counterpart on the transposed sheared `2 × 2` basis. -/
private example :
    let B : Matrix (Fin 2) (Fin 2) ℤ := ![![10, 7], ![1, 1]]
    lllIntTableCols (RowTable.ofMatrix B) = RowTable.ofMatrix ![![1, -2], ![1, 1]] := by
  let B : Matrix (Fin 2) (Fin 2) ℤ := ![![10, 7], ![1, 1]]
  let B' : Matrix (Fin 2) (Fin 2) ℤ := ![![1, -2], ![1, 1]]
  let R : Matrix (Fin 2) (Fin 2) ℤ := ![![10, 1], ![7, 1]]
  let R' : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 1], ![-2, 1]]
  change lllIntTableCols (RowTable.ofMatrix B) = RowTable.ofMatrix B'
  have hvalid : intTableValid (RowTable.ofMatrix B) = true := rfl
  have hBt : Bᵀ = R := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hOut : R'ᵀ = B' := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hrow : lllIntTable (RowTable.ofMatrix R) = RowTable.ofMatrix R' :=
    lllIntTable_sheared_example
  rw [lllIntTableCols, ite_eq_left hvalid, transposeIntTable_ofMatrix, hBt, hrow,
    transposeIntTable_ofMatrix, hOut]

/-- Fallback boundary witnesses: ragged/malformed and singular tables are returned unchanged. -/
private example :
    let ragged : IntTable := ⟨2, 2, [[1, 2], [3]]⟩
    let singular : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 2], ![2, 4]]
    lllIntTable ragged = ragged ∧
      lllIntTable (RowTable.ofMatrix singular) = RowTable.ofMatrix singular ∧
      lllIntTableCols ragged = ragged ∧
      lllIntTableCols (RowTable.ofMatrix singular) = RowTable.ofMatrix singular := by
  refine ⟨lllIntTable_eq_self_of_not_wellFormed ?_,
    lllIntTable_ofMatrix_of_det_eq_zero (by decide),
    lllIntTableCols_eq_self_of_not_wellFormed ?_,
    lllIntTableCols_ofMatrix_of_det_eq_zero (by decide)⟩ <;>
  · rintro ⟨-, -, hrow⟩
    have := hrow [3] (by simp)
    simp at this

end Cslib.Algorithms.LatticeReduction
