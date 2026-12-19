/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness

/-!
# Exact Division-Free Determinants, Gram Basis Selection, and Linear Solver

This module provides computable, division-free Bird determinants with materialized stage tables,
exact column-basis extraction via Gram determinants, and Cramer's rule for arbitrary consistent
rectangular systems over any linearly ordered field `K`, following
[OpenAI2026StronglyPolynomialLP] (Section 2).

## Main definitions

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Elimination.tabulate`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Elimination.determinant`:
  division-free Bird determinant with materialized intermediate arrays.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Elimination.columns`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Elimination.Selection`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Elimination.scan`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Elimination.columnBasis`:
  deterministic column-basis scan via Gram determinants.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Elimination.solveSquare`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Elimination.scatter`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Elimination.solve`:
  exact Cramer solver for arbitrary rectangular linear systems `A *ᵥ x = b`.

## Main results

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Elimination.determinant_eq`:
  `determinant A = A.det`.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Elimination.gram_det_ne_zero`:
  `determinant (Bᵀ * B) ≠ 0 ↔ LinearIndependent K B.col`.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Elimination.columnBasis_spec`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Elimination.columnBasis_length`:
  the extracted columns are linearly independent, span `range A.col`, and have cardinality `A.rank`.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Elimination.solve_sound`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Elimination.solve_complete`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Elimination.solve_none_iff`:
  soundness and completeness of `solve`.

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP], Section 2
* Adapted from `openai/math` at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules `OAI.Optimization.LinearProgramming.Elimination.{Basic,Solve}`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Elimination

open Matrix Module Submodule
open scoped Matrix BigOperators

variable {K : Type*} {m d r : ℕ}

/-- Materialize all entries of a square matrix in a flat array before reuse. -/
def tabulate (A : Matrix (Fin r) (Fin r) K) : Matrix (Fin r) (Fin r) K :=
  Matrix.ofArray (Array.ofFn fun j : Fin (r * r) => A j.divNat j.modNat) (by simp)

@[simp, scoped grind =]
theorem tabulate_eq (A : Matrix (Fin r) (Fin r) K) : tabulate A = A :=
  Matrix.ofArray_ofFn A

/-- Cache in-bounds entries of a Bird-determinant stage table in a materialized matrix. -/
def cacheEntries (n : ℕ) (f : ℕ → ℕ → K) : ℕ → ℕ → K :=
  let t := tabulate (Matrix.of fun i j : Fin n => f i.val j.val)
  fun i j => if hi : i < n then if hj : j < n then t ⟨i, hi⟩ ⟨j, hj⟩ else f i j else f i j

@[simp, scoped grind =]
theorem cacheEntries_eq (n : ℕ) (f : ℕ → ℕ → K) : cacheEntries n f = f := by
  funext i j
  simp [cacheEntries]

/-- Computable division-free determinant using Bird's recurrence with fresh materialized tables
at every stage. -/
def determinant [CommRing K] : {r : ℕ} → Matrix (Fin r) (Fin r) K → K
  | 0, _ => 1
  | k + 1, A =>
    let n := k + 1
    let a := Array.ofFn fun x : Fin (n * n) => A x.divNat x.modNat
    (-1 : K) ^ k * ((fun f => cacheEntries n (BirdDet.stepEntry n a f))^[k] (BirdDet.get n a)) 0 0

@[simp, scoped grind =]
theorem determinant_eq [CommRing K] (A : Matrix (Fin r) (Fin r) K) :
    determinant A = A.det := by
  cases r with
  | zero => simp [determinant]
  | succ k =>
    let a := Array.ofFn fun x : Fin ((k + 1) * (k + 1)) => A x.divNat x.modNat
    have ha : a.size = (k + 1) * (k + 1) := by simp [a]
    have heq := BirdDet.det_eq_birdDet a ha
    rw [show Matrix.ofArray a ha = A from Matrix.ofArray_ofFn A] at heq
    simpa only [determinant, cacheEntries_eq, BirdDet.birdDet_succ, a] using heq.symm

/-- Materialize a vector once before its coordinates are accessed repeatedly. -/
def tabulateVec (w : Fin d → K) : Fin d → K :=
  let a := Vector.ofFn w
  fun i => a[i]

@[simp, scoped grind =]
theorem tabulateVec_eq (w : Fin d → K) : tabulateVec w = w := by
  funext i
  simp [tabulateVec]

/-- Select the columns of `A` listed in `s`. -/
@[expose] def columns (A : Matrix (Fin m) (Fin d) K) (s : List (Fin d)) :
    Matrix (Fin m) (Fin s.length) K :=
  A.submatrix id s.get

private theorem columns_cons (A : Matrix (Fin m) (Fin d) K) (j : Fin d) (s : List (Fin d)) :
    (columns A (j :: s)).col = Fin.cons (A.col j) (columns A s).col := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- Result of a Gram-determinant column scan: selected indices and queried Gram dimensions. -/
structure Selection (d : ℕ) where
  /-- Selected independent column indices. -/
  indices : List (Fin d)
  /-- Dimensions of all Gram determinants evaluated during the scan. -/
  dimensions : List ℕ

section OrderedField

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Over a linearly ordered field, `Bᵀ * B` has nonzero determinant iff the columns of `B` are
linearly independent. -/
theorem gram_det_ne_zero (B : Matrix (Fin m) (Fin r) K) :
    determinant (Bᵀ * B) ≠ 0 ↔ LinearIndependent K B.col := by
  rw [determinant_eq, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit, ← Matrix.mulVec_injective_iff]
  change Function.Injective (Bᵀ * B).mulVecLin ↔ Function.Injective B.mulVecLin
  rw [← LinearMap.ker_eq_bot, ← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_transpose_mul_self]

/-- Scan a candidate column list, retaining each column that keeps the Gram determinant nonzero. -/
def scan (A : Matrix (Fin m) (Fin d) K) : List (Fin d) → Selection d
  | [] => ⟨[], []⟩
  | j :: js =>
    let prev := scan A js
    let cand := j :: prev.indices
    let B := columns A cand
    let idx := if determinant (Bᵀ * B) = 0 then prev.indices else cand
    ⟨idx, cand.length :: prev.dimensions⟩

private theorem scan_independent_span (A : Matrix (Fin m) (Fin d) K) (js : List (Fin d)) :
    LinearIndependent K (columns A (scan A js).indices).col ∧
    span K (Set.range (columns A (scan A js).indices).col) =
      span K (Set.range (columns A js).col) := by
  induction js with
  | nil =>
    change LinearIndependent K (columns A []).col ∧ _
    let : IsEmpty (Fin (([] : List (Fin d)).length)) := ⟨fun i => Fin.elim0 i⟩
    exact ⟨linearIndependent_empty_type, rfl⟩
  | cons j js ih =>
    let s := (scan A js).indices
    let B := columns A (j :: s)
    have hind : LinearIndependent K (columns A s).col := ih.1
    have hspan : span K (Set.range (columns A s).col) = span K (Set.range (columns A js).col) :=
      ih.2
    by_cases h : determinant (Bᵀ * B) = 0
    · have hmem : A.col j ∈ span K (Set.range (columns A s).col) := by
        by_contra hmem
        apply (gram_det_ne_zero B).2 _ h
        rw [show B = columns A (j :: s) from rfl, columns_cons, linearIndependent_finCons]
        exact ⟨hind, hmem⟩
      have eqs : (scan A (j :: js)).indices = s := ite_eq_left h
      rw [eqs, columns_cons, Fin.range_cons, span_insert_eq_span (hspan ▸ hmem)]
      exact ⟨hind, hspan⟩
    · have hli := (gram_det_ne_zero B).1 h
      have eqs : (scan A (j :: js)).indices = j :: s := ite_eq_right h
      refine ⟨eqs ▸ hli, ?_⟩
      rw [eqs, columns_cons, columns_cons, Fin.range_cons, Fin.range_cons,
        span_insert, span_insert, hspan]

omit [IsStrictOrderedRing K] in
/-- The scan performs `js.length` Gram determinant tests, each of size at most `js.length`. -/
theorem scan_cost (A : Matrix (Fin m) (Fin d) K) (js : List (Fin d)) :
    (scan A js).indices.length ≤ js.length ∧ (scan A js).dimensions.length = js.length ∧
      ∀ k ∈ (scan A js).dimensions, k ≤ js.length := by
  induction js with
  | nil => simp [scan]
  | cons j js ih =>
    simp only [scan, List.length_cons, List.mem_cons]
    refine ⟨?_, by omega, fun k hk => ?_⟩
    · split
      · exact ih.1.trans (Nat.le_succ _)
      · simpa using ih.1
    · rcases hk with rfl | hk
      · omega
      · exact (ih.2.2 k hk).trans (Nat.le_succ _)

/-- Extract an explicit linearly independent column basis of `A`. -/
def columnBasis (A : Matrix (Fin m) (Fin d) K) : List (Fin d) :=
  (scan A (List.finRange d)).indices

/-- The columns in `columnBasis A` are linearly independent and span `range A.col`. -/
theorem columnBasis_spec (A : Matrix (Fin m) (Fin d) K) :
    LinearIndependent K (columns A (columnBasis A)).col ∧
    span K (Set.range (columns A (columnBasis A)).col) = span K (Set.range A.col) := by
  obtain ⟨hi, hs⟩ := scan_independent_span A (List.finRange d)
  refine ⟨hi, hs.trans ?_⟩
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp (List.mem_finRange i)
    exact ⟨j, congrArg A.col hj⟩

/-- The length of `columnBasis A` equals `A.rank`. -/
@[simp, scoped grind =]
theorem columnBasis_length (A : Matrix (Fin m) (Fin d) K) : (columnBasis A).length = A.rank := by
  obtain ⟨hi, hs⟩ := columnBasis_spec A
  rw [← Matrix.finrank_span_range_col, ← hs]
  simpa using (finrank_span_eq_card hi).symm

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Solve a square system `A *ᵥ x = b` by Cramer's rule using Bird determinants, returning `none`
iff `A.det = 0`. -/
def solveSquare [DecidableEq K] (A : Matrix (Fin r) (Fin r) K) (b : Fin r → K) :
    Option (Fin r → K) :=
  let a := determinant A
  if a = 0 then none else
    some (tabulateVec fun i => determinant (A.updateCol i b) / a)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Closed-form Cramer formula for `solveSquare` on nonsingular matrices. -/
theorem solveSquare_formula [DecidableEq K] (A : Matrix (Fin r) (Fin r) K) (b : Fin r → K)
    (h : A.det ≠ 0) :
    solveSquare A b = some (A.det⁻¹ • A.cramer b) := by
  simp only [solveSquare, determinant_eq, ite_eq_right h, tabulateVec_eq, Option.some.injEq]
  funext i
  simp [cramer_apply, div_eq_mul_inv, mul_comm]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Soundness of `solveSquare`: any returned vector satisfies `A *ᵥ x = b`. -/
theorem solveSquare_correct [DecidableEq K] (A : Matrix (Fin r) (Fin r) K) (b x : Fin r → K)
    (h : solveSquare A b = some x) : A *ᵥ x = b := by
  by_cases hn : A.det = 0
  · simp [solveSquare, hn] at h
  · rw [solveSquare_formula A b hn, Option.some.injEq] at h
    rw [← h, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hn, one_smul]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Round-trip recovery for a nonsingular square matrix. -/
theorem solveSquare_mulVec [DecidableEq K] (A : Matrix (Fin r) (Fin r) K) (c : Fin r → K)
    (h : A.det ≠ 0) :
    solveSquare A (A *ᵥ c) = some c := by
  have heq := solveSquare_formula A (A *ᵥ c) h
  have hsol := solveSquare_correct A _ _ heq
  have hinj : Function.Injective A.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr h))
  rw [heq, hinj hsol]

/-- Scatter selected-column coefficients back into ambient coordinates `Fin d`. -/
def scatter (s : List (Fin d)) (w : Fin s.length → K) : Fin d → K :=
  tabulateVec fun j => ∑ k, if s.get k = j then w k else 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Multiplying `A` by a scattered vector agrees with multiplying `columns A s` by `w`. -/
@[simp, scoped grind =]
theorem mulVec_scatter (A : Matrix (Fin m) (Fin d) K) (s : List (Fin d)) (w : Fin s.length → K) :
    A *ᵥ scatter s w = columns A s *ᵥ w := by
  ext i
  simp only [scatter, tabulateVec_eq, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp [mul_ite, columns]

/-- Exact solver for arbitrary rectangular linear systems `A *ᵥ x = b` via Gram normal equations
on `columnBasis A` followed by an explicit consistency check. -/
def solve (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) : Option (Fin d → K) :=
  let s := columnBasis A
  let B := columns A s
  let G := tabulate (Bᵀ * B)
  let rhs := tabulateVec (Bᵀ *ᵥ b)
  match solveSquare G rhs with
  | none => none
  | some c =>
    let x := scatter s c
    if A *ᵥ x = b then some x else none

omit [IsStrictOrderedRing K] in
/-- Soundness of `solve`: every returned vector satisfies `A *ᵥ z = b`. -/
theorem solve_sound (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (z : Fin d → K)
    (h : solve A b = some z) : A *ᵥ z = b := by
  simp only [solve, tabulate_eq, tabulateVec_eq] at h
  cases hs : solveSquare ((columns A (columnBasis A))ᵀ * columns A (columnBasis A))
      ((columns A (columnBasis A))ᵀ *ᵥ b) with
  | none => simp [hs] at h
  | some c =>
    simp only [hs] at h
    split_ifs at h with hEq
    cases h
    exact hEq

/-- Completeness of `solve`: every consistent system yields `some x`. -/
theorem solve_complete (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (hx : ∃ x, A *ᵥ x = b) : ∃ x, solve A b = some x := by
  let s := columnBasis A
  let B := columns A s
  obtain ⟨hi, hs⟩ := columnBasis_spec A
  have hB : b ∈ LinearMap.range B.mulVecLin := by
    rw [Matrix.range_mulVecLin, show span K (Set.range B.col) = span K (Set.range A.col) from hs,
      ← Matrix.range_mulVecLin]
    exact hx
  obtain ⟨c, hBc⟩ := hB
  change B *ᵥ c = b at hBc
  have hdet : (Bᵀ * B).det ≠ 0 := by simpa using (gram_det_ne_zero B).2 hi
  have hG : solveSquare (Bᵀ * B) (Bᵀ *ᵥ b) = some c := by
    rw [← hBc, Matrix.mulVec_mulVec]
    exact solveSquare_mulVec _ _ hdet
  refine ⟨scatter s c, ?_⟩
  change (match solveSquare (tabulate (Bᵀ * B)) (tabulateVec (Bᵀ *ᵥ b)) with
    | none => none
    | some t => if A *ᵥ scatter s t = b then some (scatter s t) else none) = _
  simp only [tabulate_eq, tabulateVec_eq, hG, mulVec_scatter]
  exact ite_eq_left hBc

/-- `solve A b = none` iff `A *ᵥ x = b` has no solution. -/
theorem solve_none_iff (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :
    solve A b = none ↔ ¬ ∃ x, A *ᵥ x = b := by
  constructor
  · intro h hx
    obtain ⟨x, hx⟩ := solve_complete A b hx
    simp [h] at hx
  · intro h
    cases hs : solve A b with
    | none => rfl
    | some x => exact (h ⟨x, solve_sound A b x hs⟩).elim

end OrderedField

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Elimination
