/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.Hadamard
public import Mathlib.Analysis.RCLike.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.HadamardRank
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spiky rank, multi-scale AM-GM rigidity, and `Ω(n)` Hadamard lower bounds

A matrix `S : Matrix m n K` is *spiky* (`Cslib.ForMathlib.Matrix.IsSpiky`) if after permuting rows
and columns it becomes block-diagonal with rank-one blocks—equivalently, there exist block
assignments `rowBlock : m → ℕ`, `colBlock : n → ℕ` and scaling vectors `rowScale : m → K`,
`colScale : n → K` such that `S i j = if rowBlock i = colBlock j then rowScale i * colScale j
else 0` ([HambardzumyanMyasnikovRiazanovShirleyShraibman2026]). The *spiky rank*
`Cslib.ForMathlib.Matrix.spikyRank A` is the minimum number of spiky matrices whose sum equals `A`.

This module develops the core theory of spiky rank and proves two main lower-bound engines:

1. **Multi-scale AM-GM rigidity inequality
   (`Cslib.ForMathlib.Matrix.sum_sqrt_mul_rigidity_le_spikyRank`):** bucketing all spiky blocks
   dyadically by geometric mean size `√(r_t * c_t)` produces, at every scale `k`, a low-rank plus
   sparse decomposition `A = L_k + E_k` certifying
   `∑ k < K_s, √(R_k * A.rigidity R_k) ≤ spikyRank A * (|m| + |n|)` with explicit per-scale bounds
   `2 ^ (k + 1) * R_k ≤ spikyRank A * (|m| + |n|)` and
   `2 * S_k ≤ 2 ^ k * spikyRank A * (|m| + |n|)`.
2. **Multi-scale rigidity `Ω(n)` Hadamard lower bound
   (`Cslib.ForMathlib.Matrix.IsHadamard.natLog_le_six_mul_spikyRank`,
   `Cslib.ForMathlib.Matrix.IsHadamard.natLog_le_six_mul_spikyRank_of_trivialStar`):** combining
   `sum_sqrt_mul_rigidity_le_spikyRank` across intermediate dyadic scales
   `k ∈ [Nat.log 2 r + 2, Nat.log 2 |m| - Nat.log 2 r)` with the Lokam–de Wolf rigidity bound
   `IsHadamard.card_sq_le_four_mul_rigidity` (`[RCLike K]`) and
   `IsHadamard.card_sq_le_four_mul_rigidity_of_trivialStar` (every characteristic-zero field `K`
   with trivial `star`) proves `Nat.log 2 |m| ≤ 6 * spikyRank H` unconditionally (eliminating the
   `log n` loss of [HambardzumyanMyasnikovRiazanovShirleyShraibman2026]), and yields
   `n ≤ 6 * spikyRank (sylvesterHadamard K n)` over every characteristic-zero field `K`.

## Main definitions

* `Cslib.ForMathlib.Matrix.SpikyMatrix`: explicit block-diagonal rank-one certificate for a spiky
  matrix.
* `Cslib.ForMathlib.Matrix.IsSpiky`: predicate asserting a matrix is realized by a `SpikyMatrix`.
* `Cslib.ForMathlib.Matrix.spikyRank`: minimum number of spiky matrices summing to `A`.

## Main results

* `Cslib.ForMathlib.Matrix.spikyRank_add_le`, `Cslib.ForMathlib.Matrix.spikyRank_sub_le`,
  `Cslib.ForMathlib.Matrix.spikyRank_transpose`, `Cslib.ForMathlib.Matrix.spikyRank_submatrix_le`,
  `Cslib.ForMathlib.Matrix.spikyRank_map_le`: structural properties of spiky rank.
* `Cslib.ForMathlib.Matrix.exists_rigidity_scale_bounds_of_spikyRank_le`,
  `Cslib.ForMathlib.Matrix.sum_sqrt_mul_rigidity_le_spikyRank`: multi-scale AM-GM rigidity
  decomposition and sum inequality for spiky-rank decompositions.
* `Cslib.ForMathlib.Matrix.IsHadamard.natLog_le_six_mul_spikyRank`,
  `Cslib.ForMathlib.Matrix.IsHadamard.natLog_le_six_mul_spikyRank_of_trivialStar`,
  `Cslib.ForMathlib.Matrix.IsHadamard.n_le_six_mul_spikyRank`,
  `Cslib.ForMathlib.Matrix.IsHadamard.n_le_six_mul_spikyRank_of_trivialStar`,
  `Cslib.ForMathlib.Matrix.sylvesterHadamard_spikyRank_ge`: unconditional `Ω(log |m|)` and `Ω(n)`
  spiky-rank lower bounds for Hadamard matrices over `[RCLike K]` and arbitrary characteristic-zero
  fields.

## References

* [L. Hambardzumyan, K. Myasnikov, A. Riazanov, M. Shirley, and A. Shraibman,
  *Spiky Rank and Its Applications to Rigidity and Circuits*]
  [HambardzumyanMyasnikovRiazanovShirleyShraibman2026]
* [S. V. Lokam, *Complexity Lower Bounds using Linear Algebra*][Lokam2009], Definition 2.1
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix Finset

/-! ### Spiky matrices and spiky rank -/

/-- Explicit block-diagonal rank-one specification of a spiky matrix: rows and columns are
partitioned into blocks indexed by `ℕ`, and entries inside matching blocks `(i, j)` with
`rowBlock i = colBlock j` form the rank-one product `rowScale i * colScale j`. -/
structure SpikyMatrix (m n K : Type*) where
  /-- Block index assigned to each row. -/
  rowBlock : m → ℕ
  /-- Block index assigned to each column. -/
  colBlock : n → ℕ
  /-- Row scaling factor inside its block. -/
  rowScale : m → K
  /-- Column scaling factor inside its block. -/
  colScale : n → K

namespace SpikyMatrix

variable {m n K : Type*}

/-- Matrix realized by a `SpikyMatrix` specification. -/
@[expose] def toMatrix [Mul K] [Zero K] (S : SpikyMatrix m n K) : Matrix m n K :=
  Matrix.of fun i j => if S.rowBlock i = S.colBlock j then S.rowScale i * S.colScale j else 0

@[simp]
theorem toMatrix_apply [Mul K] [Zero K] (S : SpikyMatrix m n K) (i : m) (j : n) :
    S.toMatrix i j = if S.rowBlock i = S.colBlock j then S.rowScale i * S.colScale j else 0 :=
  rfl

/-- Transpose of a `SpikyMatrix` specification. -/
def transpose (S : SpikyMatrix m n K) : SpikyMatrix n m K where
  rowBlock := S.colBlock
  colBlock := S.rowBlock
  rowScale := S.colScale
  colScale := S.rowScale

@[simp]
theorem toMatrix_transpose [CommSemiring K] (S : SpikyMatrix m n K) :
    S.transpose.toMatrix = S.toMatrixᵀ := by
  ext j i
  simp only [toMatrix_apply, transpose, Matrix.transpose_apply, eq_comm, mul_comm]

/-- Submatrix restriction of a `SpikyMatrix` specification. -/
def submatrix (S : SpikyMatrix m n K) {m' n' : Type*} (f : m' → m) (g : n' → n) :
    SpikyMatrix m' n' K where
  rowBlock := S.rowBlock ∘ f
  colBlock := S.colBlock ∘ g
  rowScale := S.rowScale ∘ f
  colScale := S.colScale ∘ g

@[simp]
theorem toMatrix_submatrix [Mul K] [Zero K] (S : SpikyMatrix m n K) {m' n' : Type*}
    (f : m' → m) (g : n' → n) :
    (S.submatrix f g).toMatrix = S.toMatrix.submatrix f g := by
  ext i j
  rfl

/-- Map coefficients of a `SpikyMatrix` specification along a function. -/
def map (S : SpikyMatrix m n K) {L : Type*} (f : K → L) : SpikyMatrix m n L where
  rowBlock := S.rowBlock
  colBlock := S.colBlock
  rowScale := f ∘ S.rowScale
  colScale := f ∘ S.colScale

@[simp]
theorem toMatrix_map [NonAssocSemiring K] {L : Type*} [NonAssocSemiring L] (S : SpikyMatrix m n K)
    (f : K →+* L) : (S.map f).toMatrix = S.toMatrix.map f := by
  ext i j
  simp only [toMatrix_apply, map, Function.comp_apply, Matrix.map_apply]
  split_ifs with h
  · exact (map_mul f _ _).symm
  · exact (map_zero f).symm

end SpikyMatrix

/-- A matrix `A` is *spiky* if it is realized by a single `SpikyMatrix` block-diagonal rank-one
specification. -/
@[expose] def IsSpiky {m n K : Type*} [Mul K] [Zero K] (A : Matrix m n K) : Prop :=
  ∃ S : SpikyMatrix m n K, S.toMatrix = A

theorem isSpiky_zero {m n K : Type*} [NonAssocSemiring K] :
    IsSpiky (0 : Matrix m n K) := by
  refine ⟨⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩, ?_⟩
  ext i j
  simp only [SpikyMatrix.toMatrix_apply, ite_true, zero_mul, Matrix.zero_apply]

theorem isSpiky_const {m n K : Type*} [Mul K] [Zero K] (c d : K) :
    IsSpiky (Matrix.of fun (_ : m) (_ : n) => c * d) :=
  ⟨⟨fun _ => 0, fun _ => 0, fun _ => c, fun _ => d⟩, rfl⟩

theorem isSpiky_one {m K : Type*} [Semiring K] [DecidableEq m] [Finite m] :
    IsSpiky (1 : Matrix m m K) := by
  classical
  have := Fintype.ofFinite m
  let e : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  refine ⟨⟨fun i => (e i).val, fun j => (e j).val, fun _ => 1, fun _ => 1⟩, ?_⟩
  ext i j
  simp only [SpikyMatrix.toMatrix_apply, one_mul, Matrix.one_apply, Fin.val_inj, e.apply_eq_iff_eq]

theorem isSpiky_smul {m n K : Type*} [Semiring K] {c : K} {A : Matrix m n K}
    (hA : IsSpiky A) : IsSpiky (c • A) := by
  obtain ⟨S, rfl⟩ := hA
  refine ⟨⟨S.rowBlock, S.colBlock, fun i => c * S.rowScale i, S.colScale⟩, ?_⟩
  ext i j
  simp only [SpikyMatrix.toMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · exact mul_assoc _ _ _
  · exact (mul_zero c).symm

theorem isSpiky_neg {m n K : Type*} [Ring K] {A : Matrix m n K} (hA : IsSpiky A) :
    IsSpiky (-A) := by
  simpa only [neg_one_smul] using isSpiky_smul (c := (-1 : K)) hA

theorem isSpiky_transpose {m n K : Type*} [CommSemiring K] {A : Matrix m n K}
    (hA : IsSpiky A) : IsSpiky Aᵀ := by
  obtain ⟨S, rfl⟩ := hA
  exact ⟨S.transpose, S.toMatrix_transpose⟩

theorem isSpiky_submatrix {m n m' n' K : Type*} [Mul K] [Zero K] {A : Matrix m n K}
    (hA : IsSpiky A) (f : m' → m) (g : n' → n) : IsSpiky (A.submatrix f g) := by
  obtain ⟨S, rfl⟩ := hA
  exact ⟨S.submatrix f g, S.toMatrix_submatrix f g⟩

private theorem exists_rowwise_spikyDecomp {m n K : Type*} [NonAssocSemiring K] [Fintype m]
    (A : Matrix m n K) :
    ∃ S : Fin (Fintype.card m) → SpikyMatrix m n K, (∑ t, (S t).toMatrix) = A := by
  classical
  let e : Fin (Fintype.card m) ≃ m := (Fintype.equivFin m).symm
  refine ⟨fun t =>
    ⟨fun i => if i = e t then 0 else 1, fun _ => 0,
     fun i => if i = e t then 1 else 0, fun j => A (e t) j⟩, ?_⟩
  ext i j
  simp only [Matrix.sum_apply, SpikyMatrix.toMatrix_apply]
  rw [Finset.sum_eq_single (e.symm i)
    (fun t _ ht => by
      have hne : i ≠ e t := fun h => ht (e.symm_apply_eq.mpr h).symm
      simp only [hne, ite_false, one_ne_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [e.apply_symm_apply, ite_true, one_mul]

private theorem exists_spikyDecomp {m n K : Type*} [NonAssocSemiring K] [Finite m]
    (A : Matrix m n K) :
    ∃ k : ℕ, ∃ S : Fin k → SpikyMatrix m n K, (∑ t, (S t).toMatrix) = A := by
  have := Fintype.ofFinite m
  exact ⟨Fintype.card m, exists_rowwise_spikyDecomp A⟩

open Classical in
/-- The **spiky rank** `Cslib.ForMathlib.Matrix.spikyRank A` over `K` is the least `k : ℕ` such
that `A` is a sum of `k` spiky matrices. The `[NonAssocSemiring K]` and `[Finite m]` hypotheses
guarantee that every matrix admits a finite row-wise spiky decomposition
(`exists_spikyDecomp_of_spikyRank_eq`). -/
noncomputable def spikyRank {m n K : Type*} [NonAssocSemiring K] [Finite m]
    (A : Matrix m n K) : ℕ :=
  Nat.find (exists_spikyDecomp A)

open Classical in
theorem spikyRank_le_of_sum_eq {m n K : Type*} [NonAssocSemiring K] [Finite m] {A : Matrix m n K}
    {k : ℕ} (S : Fin k → SpikyMatrix m n K) (hS : (∑ t, (S t).toMatrix) = A) :
    spikyRank A ≤ k :=
  Nat.find_min' (exists_spikyDecomp A) ⟨S, hS⟩

open Classical in
theorem exists_spikyDecomp_of_spikyRank_eq {m n K : Type*} [NonAssocSemiring K] [Finite m]
    (A : Matrix m n K) :
    ∃ S : Fin (spikyRank A) → SpikyMatrix m n K, (∑ t, (S t).toMatrix) = A :=
  Nat.find_spec (exists_spikyDecomp A)

theorem exists_spikyDecomp_of_spikyRank_le {m n K : Type*} [NonAssocSemiring K] [Finite m]
    {A : Matrix m n K} {r : ℕ} (hr : spikyRank A ≤ r) :
    ∃ S : Fin r → SpikyMatrix m n K, (∑ t, (S t).toMatrix) = A := by
  obtain ⟨S₀, hS₀⟩ := exists_spikyDecomp_of_spikyRank_eq A
  let S : Fin r → SpikyMatrix m n K := fun t =>
    if ht : t.val < spikyRank A then S₀ ⟨t.val, ht⟩ else ⟨0, 0, 0, 0⟩
  refine ⟨S, ?_⟩
  rw [← hS₀, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hr)))
    fun t _ hnot => by
      have hge : ¬ t.val < spikyRank A := fun ht =>
        hnot (Finset.mem_map.mpr ⟨⟨t.val, ht⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      ext i j
      simp only [S, dite_eq_right hge, SpikyMatrix.toMatrix_apply, Pi.zero_apply, ite_true,
        zero_mul, Matrix.zero_apply],
    Finset.sum_map]
  exact Finset.sum_congr rfl fun u _ => by
    simp only [S, Fin.coe_castLEEmb, Fin.val_castLE, u.isLt, dite_true, Fin.eta]

@[simp]
theorem spikyRank_zero {m n K : Type*} [NonAssocSemiring K] [Finite m] :
    spikyRank (0 : Matrix m n K) = 0 :=
  Nat.eq_zero_of_le_zero <| spikyRank_le_of_sum_eq Fin.elim0 (by simp)

theorem spikyRank_le_one_of_isSpiky {m n K : Type*} [NonAssocSemiring K] [Finite m]
    {A : Matrix m n K} (hA : IsSpiky A) : spikyRank A ≤ 1 := by
  obtain ⟨S, rfl⟩ := hA
  exact spikyRank_le_of_sum_eq (fun _ => S) (by simp)

theorem spikyRank_eq_zero_iff {m n K : Type*} [NonAssocSemiring K] [Finite m]
    {A : Matrix m n K} : spikyRank A = 0 ↔ A = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ spikyRank_zero⟩
  obtain ⟨S, hS⟩ := exists_spikyDecomp_of_spikyRank_eq A
  rw [← hS]
  exact Finset.sum_eq_zero fun t _ => Fin.elim0 (h ▸ t)

theorem spikyRank_one_le {m K : Type*} [Semiring K] [DecidableEq m] [Finite m] :
    spikyRank (1 : Matrix m m K) ≤ 1 :=
  spikyRank_le_one_of_isSpiky isSpiky_one

theorem spikyRank_const_le {m n K : Type*} [NonAssocSemiring K] [Finite m] (c d : K) :
    spikyRank (Matrix.of fun (_ : m) (_ : n) => c * d) ≤ 1 :=
  spikyRank_le_one_of_isSpiky (isSpiky_const c d)

theorem spikyRank_le_card_rows {m n K : Type*} [NonAssocSemiring K] [Fintype m]
    (A : Matrix m n K) : spikyRank A ≤ Fintype.card m := by
  obtain ⟨S, hS⟩ := exists_rowwise_spikyDecomp A
  exact spikyRank_le_of_sum_eq S hS

theorem spikyRank_add_le {m n K : Type*} [NonAssocSemiring K] [Finite m]
    (A B : Matrix m n K) : spikyRank (A + B) ≤ spikyRank A + spikyRank B := by
  obtain ⟨S₁, hS₁⟩ := exists_spikyDecomp_of_spikyRank_eq A
  obtain ⟨S₂, hS₂⟩ := exists_spikyDecomp_of_spikyRank_eq B
  refine spikyRank_le_of_sum_eq (Fin.append S₁ S₂) ?_
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, hS₁, hS₂]

/-- Subadditivity of spiky rank across finite sums. -/
theorem spikyRank_finset_sum_le {m n K ι : Type*} [NonAssocSemiring K] [Finite m]
    (s : Finset ι) (f : ι → Matrix m n K) :
    spikyRank (∑ t ∈ s, f t) ≤ ∑ t ∈ s, spikyRank (f t) := by
  classical
  refine s.induction (by simp) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (spikyRank_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem spikyRank_smul_le {m n K : Type*} [Semiring K] [Finite m]
    (c : K) (A : Matrix m n K) : spikyRank (c • A) ≤ spikyRank A := by
  obtain ⟨S, hS⟩ := exists_spikyDecomp_of_spikyRank_eq A
  conv_lhs => rw [← hS, Finset.smul_sum]
  refine (spikyRank_finset_sum_le _ _).trans ?_
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using
    Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) =>
      spikyRank_le_one_of_isSpiky (isSpiky_smul ⟨S t, rfl⟩)

theorem spikyRank_neg {m n K : Type*} [Ring K] [Finite m] (A : Matrix m n K) :
    spikyRank (-A) = spikyRank A := by
  refine le_antisymm ?_ ?_
  · simpa only [neg_one_smul] using spikyRank_smul_le (-1 : K) A
  · simpa only [neg_one_smul, neg_neg] using spikyRank_smul_le (-1 : K) (-A)

theorem spikyRank_sub_le {m n K : Type*} [Ring K] [Finite m]
    (A B : Matrix m n K) : spikyRank (A - B) ≤ spikyRank A + spikyRank B := by
  rw [sub_eq_add_neg, ← spikyRank_neg B]
  exact spikyRank_add_le A (-B)

private theorem spikyRank_transpose_le {m n K : Type*} [CommSemiring K] [Finite m] [Finite n]
    (A : Matrix m n K) : spikyRank Aᵀ ≤ spikyRank A := by
  obtain ⟨S, hS⟩ := exists_spikyDecomp_of_spikyRank_eq A
  refine spikyRank_le_of_sum_eq (fun t => (S t).transpose) ?_
  simp_rw [SpikyMatrix.toMatrix_transpose]
  rw [← Matrix.transpose_sum, hS]

theorem spikyRank_transpose {m n K : Type*} [CommSemiring K] [Finite m] [Finite n]
    (A : Matrix m n K) : spikyRank Aᵀ = spikyRank A :=
  le_antisymm (spikyRank_transpose_le A)
    (by simpa only [Matrix.transpose_transpose] using spikyRank_transpose_le Aᵀ)

theorem spikyRank_le_card_cols {m n K : Type*} [CommSemiring K] [Finite m] [Fintype n]
    (A : Matrix m n K) : spikyRank A ≤ Fintype.card n := by
  rw [← spikyRank_transpose]
  exact spikyRank_le_card_rows Aᵀ

theorem spikyRank_submatrix_le {m n m' n' K : Type*} [NonAssocSemiring K] [Finite m] [Finite m']
    (A : Matrix m n K) (f : m' → m) (g : n' → n) :
    spikyRank (A.submatrix f g) ≤ spikyRank A := by
  obtain ⟨S, hS⟩ := exists_spikyDecomp_of_spikyRank_eq A
  refine spikyRank_le_of_sum_eq (fun t => (S t).submatrix f g) ?_
  ext i j
  simp only [Matrix.sum_apply, SpikyMatrix.toMatrix_submatrix, Matrix.submatrix_apply, ← hS]

theorem spikyRank_map_le {m n K L : Type*} [NonAssocSemiring K] [NonAssocSemiring L] [Finite m]
    (f : K →+* L) (A : Matrix m n K) : spikyRank (A.map f) ≤ spikyRank A := by
  obtain ⟨S, hS⟩ := exists_spikyDecomp_of_spikyRank_eq A
  refine spikyRank_le_of_sum_eq (fun t => (S t).map f) ?_
  ext i j
  simp only [Matrix.sum_apply, SpikyMatrix.toMatrix_map, Matrix.map_apply, map_sum, ← hS]

/-! ### Multi-scale AM-GM rigidity inequality -/

private def activeBlocks {m n K : Type*} [Fintype m] [Fintype n] (S : SpikyMatrix m n K) :
    Finset ℕ :=
  (Finset.univ.image S.rowBlock) ∩ (Finset.univ.image S.colBlock)

private def blockRows {m n K : Type*} [Fintype m] (S : SpikyMatrix m n K) (b : ℕ) : Finset m :=
  Finset.univ.filter fun i => S.rowBlock i = b

private def blockCols {m n K : Type*} [Fintype n] (S : SpikyMatrix m n K) (b : ℕ) : Finset n :=
  Finset.univ.filter fun j => S.colBlock j = b

private theorem sum_card_fiber_le {α : Type*} [Fintype α] (s : Finset ℕ) (f : α → ℕ) :
    ∑ b ∈ s, #(Finset.univ.filter fun x => f x = b) ≤ Fintype.card α := by
  classical
  rw [← Finset.card_biUnion fun b₁ _ b₂ _ hb => Finset.disjoint_left.mpr fun x h₁ h₂ =>
    hb (((Finset.mem_filter.mp h₁).right).symm.trans (Finset.mem_filter.mp h₂).right)]
  exact Finset.card_le_univ _

private theorem sum_block_perim_le {m n K : Type*} [Fintype m] [Fintype n]
    (S : SpikyMatrix m n K) :
    ∑ b ∈ activeBlocks S, (#(blockRows S b) + #(blockCols S b)) ≤
      Fintype.card m + Fintype.card n := by
  rw [Finset.sum_add_distrib]
  exact Nat.add_le_add (sum_card_fiber_le _ _) (sum_card_fiber_le _ _)

private theorem block_area_pos {m n K : Type*} [Fintype m] [Fintype n]
    (S : SpikyMatrix m n K) {b : ℕ} (hb : b ∈ activeBlocks S) :
    0 < #(blockRows S b) * #(blockCols S b) := by
  simp only [activeBlocks, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and] at hb
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hb
  exact Nat.mul_pos
    (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
    (Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)

private theorem two_pow_le_avg_of_pow_four_le {a b j : ℕ} (h : 4 ^ j ≤ a * b) :
    2 ^ (j + 1) ≤ a + b := by
  refine (Nat.pow_le_pow_iff_left (by omega : 2 ≠ 0)).mp ?_
  have h4 : (2 ^ (j + 1)) ^ 2 = 4 * 4 ^ j := by
    rw [pow_succ 2 j, mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
    norm_num
    ring
  nlinarith [sq_nonneg ((a : ℤ) - b)]

private theorem two_mul_area_le_two_pow_mul_sum {a b k : ℕ} (h : a * b ≤ 4 ^ k) :
    2 * (a * b) ≤ 2 ^ k * (a + b) := by
  refine (Nat.pow_le_pow_iff_left (by omega : 2 ≠ 0)).mp ?_
  have h4 : (2 ^ k) ^ 2 = 4 ^ k := by
    rw [← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  have h1 : 4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  calc (2 * (a * b)) ^ 2 = (4 * (a * b)) * (a * b) := by ring
    _ ≤ (a + b) ^ 2 * 4 ^ k := Nat.mul_le_mul h1 h
    _ = (2 ^ k * (a + b)) ^ 2 := by rw [mul_pow, h4, mul_comm]

private theorem sum_two_pow_range_le (j : ℕ) :
    ∑ k ∈ Finset.range (j + 1), (2 : ℝ) ^ k ≤ 2 * (2 : ℝ) ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

private def blockScale {m n K : Type*} [Fintype m] [Fintype n] (S : SpikyMatrix m n K)
    (b : ℕ) : ℕ :=
  Nat.log 4 (#(blockRows S b) * #(blockCols S b))

private def blockMat {m n K : Type*} [Mul K] [Zero K] (S : SpikyMatrix m n K) (b : ℕ) :
    Matrix m n K :=
  Matrix.of fun i j =>
    (if S.rowBlock i = b then S.rowScale i else 0) *
    (if S.colBlock j = b then S.colScale j else 0)

private theorem spikyMatrix_eq_sum_blockMat {m n K : Type*} [Fintype m] [Fintype n]
    [NonAssocSemiring K] (S : SpikyMatrix m n K) :
    ∑ b ∈ activeBlocks S, blockMat S b = S.toMatrix := by
  classical
  ext i j
  simp only [Matrix.sum_apply, blockMat, Matrix.of_apply, SpikyMatrix.toMatrix_apply]
  by_cases hij : S.rowBlock i = S.colBlock j
  · rw [Finset.sum_eq_single (S.rowBlock i)
      (fun _ _ hb => by simp only [hb.symm, ite_false, zero_mul])
      (fun h => absurd (by
        simp only [activeBlocks, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨⟨i, rfl⟩, ⟨j, hij.symm⟩⟩) h)]
    simp only [hij, ite_true]
  · simp only [hij, ite_false]
    exact Finset.sum_eq_zero fun b _ => by
      split_ifs <;> first | omega | exact mul_zero _ | exact zero_mul _

private theorem rigidity_le_of_dyadic_cutoff {m n K : Type*} [Fintype m] [Fintype n] [Field K]
    {A : Matrix m n K} {r : ℕ} (D : Fin r → SpikyMatrix m n K)
    (hD : (∑ t, (D t).toMatrix) = A) (k : ℕ) :
    A.rigidity (∑ t : Fin r, #((activeBlocks (D t)).filter fun b => k ≤ blockScale (D t) b)) ≤
      ∑ t : Fin r, ∑ b ∈ (activeBlocks (D t)).filter fun b => blockScale (D t) b < k,
        #(blockRows (D t) b) * #(blockCols (D t) b) := by
  classical
  let L : Matrix m n K :=
    ∑ t : Fin r, ∑ b ∈ (activeBlocks (D t)).filter (fun b => k ≤ blockScale (D t) b),
      blockMat (D t) b
  let E : Matrix m n K :=
    ∑ t : Fin r, ∑ b ∈ (activeBlocks (D t)).filter (fun b => blockScale (D t) b < k),
      blockMat (D t) b
  have hLE : L + E = A := by
    rw [← Finset.sum_add_distrib, ← hD]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp_rw [← not_le (a := k)]
    rw [Finset.sum_filter_add_sum_filter_not, spikyMatrix_eq_sum_blockMat]
  have hrank : L.rank ≤
      ∑ t : Fin r, #((activeBlocks (D t)).filter fun b => k ≤ blockScale (D t) b) :=
    (Matrix.rank_finset_sum_le _ _).trans <| Finset.sum_le_sum fun t _ =>
      (Matrix.rank_finset_sum_le _ _).trans <|
        (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => Matrix.rank_outer_le_one _ _).trans_eq
          (by simp)
  have hdiff : Matrix.diffCount A L ≤
      ∑ t : Fin r, ∑ b ∈ (activeBlocks (D t)).filter fun b => blockScale (D t) b < k,
        #(blockRows (D t) b) * #(blockCols (D t) b) := by
    rw [Matrix.diffCount_eq_card_filter]
    let supp : Finset (m × n) := Finset.univ.biUnion fun t =>
      ((activeBlocks (D t)).filter fun b => blockScale (D t) b < k).biUnion fun b =>
        blockRows (D t) b ×ˢ blockCols (D t) b
    have hsub : (Finset.univ.filter fun p : m × n => A p.1 p.2 ≠ L p.1 p.2) ⊆ supp := by
      intro ⟨i, j⟩ hp
      by_contra hnot
      have hE0 : E i j = 0 := by
        simp only [E, blockMat, Matrix.sum_apply, Matrix.of_apply]
        refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun b hb => ?_
        by_cases hi : (D t).rowBlock i = b <;> by_cases hj : (D t).colBlock j = b
        · exact absurd (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, Finset.mem_biUnion.mpr
            ⟨b, hb, Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩⟩⟩) hnot
        · simp only [hj, ite_false, mul_zero]
        · simp only [hi, ite_false, zero_mul]
        · simp only [hi, ite_false, zero_mul]
      have hAL : L i j + E i j = A i j := congrArg (fun M : Matrix m n K => M i j) hLE
      rw [hE0, add_zero] at hAL
      exact (Finset.mem_filter.mp hp).2 hAL.symm
    exact (Finset.card_le_card hsub).trans <| Finset.card_biUnion_le.trans <|
      Finset.sum_le_sum fun t _ => Finset.card_biUnion_le.trans <|
        Finset.sum_le_sum fun b _ => (Finset.card_product _ _).le
  exact (Matrix.rigidity_le hrank).trans hdiff

private theorem sum_dyadic_upper_kernel_le (K_scales M : ℕ) (U : ℕ → ℝ) (hU : ∀ j, 0 ≤ U j) :
    ∑ k ∈ Finset.range K_scales,
      ∑ j ∈ Finset.range M, (if k ≤ j then (2 : ℝ) ^ ((k : ℤ) - (j : ℤ)) * U j else 0) ≤
      2 * ∑ j ∈ Finset.range M, U j := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [show ∑ k ∈ Finset.range K_scales,
        (if k ≤ j then (2 : ℝ) ^ ((k : ℤ) - (j : ℤ)) * U j else 0) =
      (∑ k ∈ (Finset.range K_scales).filter (· ≤ j), (2 : ℝ) ^ ((k : ℤ) - (j : ℤ))) * U j by
    rw [Finset.sum_filter]
    sum_ring [ite_mul, zero_mul]]
  refine mul_le_mul_of_nonneg_right ?_ (hU j)
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2))
    fun _ _ _ => by positivity).trans ?_
  have heq : ∑ k ∈ Finset.range (j + 1), (2 : ℝ) ^ ((k : ℤ) - (j : ℤ)) =
      (∑ k ∈ Finset.range (j + 1), (2 : ℝ) ^ k) * (2 : ℝ) ^ (-(j : ℤ)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by
      rw [← zpow_natCast (2 : ℝ) k, ← zpow_add₀ two_ne_zero, sub_eq_add_neg]
  rw [heq]
  refine (mul_le_mul_of_nonneg_right (sum_two_pow_range_le j) (by positivity)).trans_eq ?_
  rw [mul_assoc, ← zpow_natCast (2 : ℝ) j, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero,
    mul_one]

private theorem sum_dyadic_lower_kernel_le (K_scales M : ℕ) (U : ℕ → ℝ) (hU : ∀ j, 0 ≤ U j) :
    ∑ k ∈ Finset.range K_scales,
      ∑ j ∈ Finset.range M, (if j < k then (2 : ℝ) ^ ((j : ℤ) - (k : ℤ)) * U j else 0) ≤
      ∑ j ∈ Finset.range M, U j := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [show ∑ k ∈ Finset.range K_scales,
        (if j < k then (2 : ℝ) ^ ((j : ℤ) - (k : ℤ)) * U j else 0) =
      (∑ k ∈ (Finset.range K_scales).filter (j < ·), (2 : ℝ) ^ ((j : ℤ) - (k : ℤ))) * U j by
    rw [Finset.sum_filter]
    sum_ring [ite_mul, zero_mul]]
  refine (mul_le_mul_of_nonneg_right ?_ (hU j)).trans_eq (one_mul _)
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Ico (j + 1) (max (j + 1) K_scales))
    (fun k hk => by
      rw [Finset.mem_filter, Finset.mem_range] at hk
      exact Finset.mem_Ico.mpr ⟨hk.2, lt_max_of_lt_right hk.1⟩)
    fun _ _ _ => by positivity).trans ?_
  rw [Finset.sum_Ico_eq_sum_range,
    Finset.sum_congr rfl fun m _ => show (2 : ℝ) ^ ((j : ℤ) - ((j + 1 + m : ℕ) : ℤ)) =
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m by
      rw [show (j : ℤ) - ((j + 1 + m : ℕ) : ℤ) = -((m + 1 : ℕ) : ℤ) by omega,
        _root_.zpow_neg, zpow_natCast, ← inv_pow, ← one_div, pow_succ'],
    ← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (max (j + 1) K_scales - (j + 1)) := by positivity
  linarith [show (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ (max (j + 1) K_scales - (j + 1)) - 1) /
    (1 / 2 - 1)) = 1 - (1 / 2 : ℝ) ^ (max (j + 1) K_scales - (j + 1)) by ring]

private theorem sum_blocks_fiberwise_le {m n K : Type*} [Fintype m] [Fintype n] {r M : ℕ}
    (D : Fin r → SpikyMatrix m n K)
    (hsc_lt : ∀ (t : Fin r) {b : ℕ}, b ∈ activeBlocks (D t) → blockScale (D t) b ∈ Finset.range M)
    (P : ℕ → Prop) [DecidablePred P] (f : Fin r → ℕ → ℝ) (w : ℕ → ℝ)
    (hbound : ∀ j ∈ Finset.range M, P j → ∀ (t : Fin r) (b : ℕ),
      b ∈ (activeBlocks (D t)).filter (fun b => blockScale (D t) b = j) →
      f t b ≤ w j * ((#(blockRows (D t) b) : ℝ) + (#(blockCols (D t) b) : ℝ))) :
    (∑ t : Fin r, ∑ b ∈ (activeBlocks (D t)).filter (fun b => P (blockScale (D t) b)), f t b) ≤
      ∑ j ∈ Finset.range M, if P j then
        w j * ((∑ t : Fin r, ∑ b ∈ (activeBlocks (D t)).filter (fun b => blockScale (D t) b = j),
          (#(blockRows (D t) b) + #(blockCols (D t) b)) : ℕ) : ℝ)
      else 0 := by
  classical
  have hfiber :
      (∑ t : Fin r, ∑ b ∈ (activeBlocks (D t)).filter (fun b => P (blockScale (D t) b)), f t b) =
        ∑ j ∈ Finset.range M, if P j then
          ∑ t : Fin r, ∑ b ∈ (activeBlocks (D t)).filter (fun b => blockScale (D t) b = j), f t b
        else 0 := by
    have h1 :
        (∑ t : Fin r, ∑ b ∈ (activeBlocks (D t)).filter (fun b => P (blockScale (D t) b)), f t b) =
        ∑ t : Fin r, ∑ j ∈ Finset.range M,
          ∑ b ∈ (activeBlocks (D t)).filter (fun b => blockScale (D t) b = j),
            if P (blockScale (D t) b) then f t b else 0 :=
      Finset.sum_congr rfl fun t _ => (Finset.sum_filter _ _).trans
        (Finset.sum_fiberwise_of_maps_to (fun b hb => hsc_lt t hb) _).symm
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hP
    · exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b hb => by
        simp only [(Finset.mem_filter.mp hb).2, hP, ite_true]
    · exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun b hb => by
        simp only [(Finset.mem_filter.mp hb).2, hP, ite_false]
  rw [hfiber]
  refine Finset.sum_le_sum fun j hj => ?_
  split_ifs with hP
  · push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun b hb => hbound j hj hP t b hb
  · exact le_rfl

private theorem dyadic_rank_le_upper_sum {m n K : Type*} [Fintype m] [Fintype n] {r M : ℕ}
    (D : Fin r → SpikyMatrix m n K)
    (hsc_lt : ∀ (t : Fin r) {b : ℕ}, b ∈ activeBlocks (D t) →
      blockScale (D t) b ∈ Finset.range M) (k : ℕ) :
    ((∑ t : Fin r, #((activeBlocks (D t)).filter fun b => k ≤ blockScale (D t) b) : ℕ) : ℝ) ≤
      ((2 : ℝ) ^ (-(k : ℤ)) / 2) * ∑ j ∈ Finset.range M,
        if k ≤ j then (2 : ℝ) ^ ((k : ℤ) - (j : ℤ)) *
          ((∑ t : Fin r, ∑ b ∈ (activeBlocks (D t)).filter (fun b => blockScale (D t) b = j),
            (#(blockRows (D t) b) + #(blockCols (D t) b)) : ℕ) : ℝ)
        else 0 := by
  classical
  have hrew :
      ((∑ t : Fin r, #((activeBlocks (D t)).filter fun b => k ≤ blockScale (D t) b) : ℕ) : ℝ) =
      ∑ t : Fin r,
        ∑ b ∈ (activeBlocks (D t)).filter (fun b => k ≤ blockScale (D t) b), (1 : ℝ) := by
    simp only [Nat.cast_sum, Finset.card_eq_sum_ones, Nat.cast_one]
  rw [hrew, Finset.mul_sum]
  simp_rw [mul_ite, mul_zero, ← mul_assoc]
  refine sum_blocks_fiberwise_le D hsc_lt (k ≤ ·) (fun _ _ => 1) _ fun j _ _ t b hb => ?_
  obtain ⟨hb_act, hsc_eq⟩ := Finset.mem_filter.mp hb
  have hpow : 2 ^ (j + 1) ≤ #(blockRows (D t) b) + #(blockCols (D t) b) :=
    two_pow_le_avg_of_pow_four_le
      (hsc_eq ▸ Nat.pow_log_le_self 4 (block_area_pos (D t) hb_act).ne')
  have hpowR : (2 : ℝ) ^ ((j : ℤ) + 1) ≤
      (#(blockRows (D t) b) : ℝ) + (#(blockCols (D t) b) : ℝ) := by
    exact_mod_cast hpow
  have hcoeff : ((2 : ℝ) ^ (-(k : ℤ)) / 2) * (2 : ℝ) ^ ((k : ℤ) - (j : ℤ)) *
      (2 : ℝ) ^ ((j : ℤ) + 1) = 1 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero,
      show -(k : ℤ) + ((k : ℤ) - (j : ℤ)) + ((j : ℤ) + 1) = 1 by omega]
    norm_num
  have hnn : (0 : ℝ) ≤ ((2 : ℝ) ^ (-(k : ℤ)) / 2) * (2 : ℝ) ^ ((k : ℤ) - (j : ℤ)) := by positivity
  nlinarith

private theorem dyadic_sparsity_le_lower_sum {m n K : Type*} [Fintype m] [Fintype n] {r M : ℕ}
    (D : Fin r → SpikyMatrix m n K)
    (hsc_lt : ∀ (t : Fin r) {b : ℕ}, b ∈ activeBlocks (D t) →
      blockScale (D t) b ∈ Finset.range M) (k : ℕ) :
    ((∑ t : Fin r, ∑ b ∈ (activeBlocks (D t)).filter fun b => blockScale (D t) b < k,
        #(blockRows (D t) b) * #(blockCols (D t) b) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (k : ℤ) * ∑ j ∈ Finset.range M,
        if j < k then (2 : ℝ) ^ ((j : ℤ) - (k : ℤ)) *
          ((∑ t : Fin r, ∑ b ∈ (activeBlocks (D t)).filter (fun b => blockScale (D t) b = j),
            (#(blockRows (D t) b) + #(blockCols (D t) b)) : ℕ) : ℝ)
        else 0 := by
  classical
  have hrew : ((∑ t : Fin r, ∑ b ∈ (activeBlocks (D t)).filter fun b => blockScale (D t) b < k,
        #(blockRows (D t) b) * #(blockCols (D t) b) : ℕ) : ℝ) =
      ∑ t : Fin r, ∑ b ∈ (activeBlocks (D t)).filter (fun b => blockScale (D t) b < k),
        ((#(blockRows (D t) b) * #(blockCols (D t) b) : ℕ) : ℝ) := by
    simp only [Nat.cast_sum]
  rw [hrew, Finset.mul_sum]
  simp_rw [mul_ite, mul_zero, ← mul_assoc]
  refine sum_blocks_fiberwise_le D hsc_lt (· < k) _ _ fun j _ _ t b hb => ?_
  have hlt : #(blockRows (D t) b) * #(blockCols (D t) b) ≤ 4 ^ (j + 1) :=
    (Finset.mem_filter.mp hb).2 ▸ (Nat.lt_pow_succ_log_self (by norm_num : 1 < 4) _).le
  have hnat := two_mul_area_le_two_pow_mul_sum hlt
  have harea : #(blockRows (D t) b) * #(blockCols (D t) b) ≤
      2 ^ j * (#(blockRows (D t) b) + #(blockCols (D t) b)) := by
    rw [pow_succ'] at hnat
    linarith
  rw [← zpow_add₀ two_ne_zero, show (k : ℤ) + ((j : ℤ) - (k : ℤ)) = (j : ℤ) by omega]
  exact_mod_cast harea

private theorem sum_sqrt_dyadic_le {m n K : Type*} [Fintype m] [Fintype n] [Field K]
    {A : Matrix m n K} {r : ℕ} (D : Fin r → SpikyMatrix m n K)
    (h1 : ∀ k, A.rigidity (∑ t : Fin r, #((activeBlocks (D t)).filter fun b =>
        k ≤ blockScale (D t) b)) ≤
      ∑ t : Fin r, ∑ b ∈ (activeBlocks (D t)).filter fun b => blockScale (D t) b < k,
        #(blockRows (D t) b) * #(blockCols (D t) b))
    (K_scales : ℕ) :
    let R (k : ℕ) : ℕ :=
      ∑ t : Fin r, #((activeBlocks (D t)).filter fun b => k ≤ blockScale (D t) b)
    (∑ k ∈ Finset.range K_scales, Real.sqrt ((R k : ℝ) * (A.rigidity (R k) : ℝ))) ≤
      (r : ℝ) * ((Fintype.card m + Fintype.card n : ℕ) : ℝ) := by
  classical
  intro R
  let M : ℕ := (∑ t : Fin r, ∑ b ∈ activeBlocks (D t), (blockScale (D t) b + 1)) + 1
  have hsc_lt : ∀ (t : Fin r) {b : ℕ}, b ∈ activeBlocks (D t) →
      blockScale (D t) b ∈ Finset.range M := fun t b hb =>
    Finset.mem_range.mpr <| Nat.lt_succ_of_le <|
      (Nat.le_succ _).trans <|
        (Finset.single_le_sum (f := fun b' => blockScale (D t) b' + 1)
          (fun _ _ => Nat.zero_le _) hb).trans <|
        Finset.single_le_sum (f := fun t' => ∑ b' ∈ activeBlocks (D t'), (blockScale (D t') b' + 1))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  let U_nat (j : ℕ) : ℕ := ∑ t : Fin r,
    ∑ b ∈ (activeBlocks (D t)).filter (fun b => blockScale (D t) b = j),
      (#(blockRows (D t) b) + #(blockCols (D t) b))
  let U (j : ℕ) : ℝ := (U_nat j : ℝ)
  have hU_sum :
      ∑ j ∈ Finset.range M, U j ≤ (r : ℝ) * ((Fintype.card m + Fintype.card n : ℕ) : ℝ) := by
    have hnat : ∑ j ∈ Finset.range M, U_nat j ≤ r * (Fintype.card m + Fintype.card n) := by
      dsimp only [U_nat]
      rw [Finset.sum_comm, Finset.sum_congr rfl fun t _ =>
        Finset.sum_fiberwise_of_maps_to (fun b hb => hsc_lt t hb) _]
      exact (Finset.sum_le_sum fun t _ => sum_block_perim_le (D t)).trans_eq
        (by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul])
    dsimp only [U]
    exact_mod_cast hnat
  let As (k : ℕ) : ℝ :=
    ∑ j ∈ Finset.range M, if k ≤ j then (2 : ℝ) ^ ((k : ℤ) - (j : ℤ)) * U j else 0
  let Bs (k : ℕ) : ℝ :=
    ∑ j ∈ Finset.range M, if j < k then (2 : ℝ) ^ ((j : ℤ) - (k : ℤ)) * U j else 0
  have hsqrt_le (k : ℕ) : Real.sqrt ((R k : ℝ) * (A.rigidity (R k) : ℝ)) ≤ As k / 4 + Bs k / 2 := by
    have hAs_nn : 0 ≤ As k := Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have hBs_nn : 0 ≤ Bs k := Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have hprod : (R k : ℝ) * (A.rigidity (R k) : ℝ) ≤ (As k / 2) * Bs k := by
      refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h1 k)) (Nat.cast_nonneg _)).trans ?_
      refine (mul_le_mul (dyadic_rank_le_upper_sum D hsc_lt k)
        (dyadic_sparsity_le_lower_sum D hsc_lt k) (Nat.cast_nonneg _)
        (mul_nonneg (by positivity) hAs_nn)).trans_eq ?_
      have hcancel : (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ (k : ℤ) = 1 := by
        rw [← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
      linear_combination (As k / 2 * Bs k) * hcancel
    exact Real.sqrt_le_iff.mpr
      ⟨by positivity, hprod.trans (by nlinarith [sq_nonneg (As k / 2 - Bs k)])⟩
  have hU_nn : ∀ j, 0 ≤ U j := fun _ => Nat.cast_nonneg _
  have hsum : ∑ k ∈ Finset.range K_scales, Real.sqrt ((R k : ℝ) * (A.rigidity (R k) : ℝ)) ≤
      (∑ k ∈ Finset.range K_scales, As k) / 4 + (∑ k ∈ Finset.range K_scales, Bs k) / 2 :=
    (Finset.sum_le_sum fun k _ => hsqrt_le k).trans_eq
      (by rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div])
  linarith [sum_dyadic_upper_kernel_le K_scales M U hU_nn,
    sum_dyadic_lower_kernel_le K_scales M U hU_nn]

/-- **Multi-scale AM-GM rigidity inequality for spiky rank.** For any matrix `A : Matrix m n K`
over a field `K` with `A.spikyRank ≤ r` and any number of dyadic scales `K_scales`, there exist
sequences of target ranks `R : ℕ → ℕ` and sparsity bounds `S : ℕ → ℕ` such that:
1. `A.rigidity (R k) ≤ S k` for all `k`;
2. `2 ^ (k + 1) * R k ≤ r * (|m| + |n|)` for all `k`;
3. `2 * S k ≤ 2 ^ k * r * (|m| + |n|)` for all `k`; and
4. `∑ k ∈ range K_scales, √(R k * A.rigidity (R k)) ≤ r * (|m| + |n|)`. -/
theorem exists_rigidity_scale_bounds_of_spikyRank_le {m n K : Type*} [Fintype m] [Fintype n]
    [Field K] {A : Matrix m n K} {r : ℕ} (hr : spikyRank A ≤ r) (K_scales : ℕ) :
    ∃ (R S : ℕ → ℕ),
      (∀ k, A.rigidity (R k) ≤ S k) ∧
      (∀ k, 2 ^ (k + 1) * R k ≤ r * (Fintype.card m + Fintype.card n)) ∧
      (∀ k, 2 * S k ≤ 2 ^ k * r * (Fintype.card m + Fintype.card n)) ∧
      (∑ k ∈ Finset.range K_scales, Real.sqrt ((R k : ℝ) * (A.rigidity (R k) : ℝ))) ≤
        (r : ℝ) * ((Fintype.card m + Fintype.card n : ℕ) : ℝ) := by
  classical
  obtain ⟨D, hD⟩ := exists_spikyDecomp_of_spikyRank_le hr
  let R (k : ℕ) : ℕ :=
    ∑ t : Fin r, #((activeBlocks (D t)).filter fun b => k ≤ blockScale (D t) b)
  let S (k : ℕ) : ℕ :=
    ∑ t : Fin r, ∑ b ∈ (activeBlocks (D t)).filter fun b => blockScale (D t) b < k,
      #(blockRows (D t) b) * #(blockCols (D t) b)
  have h1 : ∀ k, A.rigidity (R k) ≤ S k := rigidity_le_of_dyadic_cutoff D hD
  refine ⟨R, S, h1, fun k => ?_, fun k => ?_, sum_sqrt_dyadic_le D h1 K_scales⟩
  · rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun t _ => ?_).trans <|
      (Finset.sum_le_sum fun t _ => sum_block_perim_le (D t)).trans_eq
        (by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul])
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun b hb => ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    obtain ⟨hb_act, hle⟩ := Finset.mem_filter.mp hb
    exact two_pow_le_avg_of_pow_four_le ((Nat.pow_le_pow_right (by omega) hle).trans
      (Nat.pow_log_le_self 4 (block_area_pos (D t) hb_act).ne'))
  · rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun t _ => ?_).trans <|
      (Finset.sum_le_sum fun t _ => Nat.mul_le_mul_left (2 ^ k) (sum_block_perim_le (D t))).trans_eq
        (by
          rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
          ring)
    rw [Finset.mul_sum, Finset.mul_sum]
    exact (Finset.sum_le_sum fun b hb => two_mul_area_le_two_pow_mul_sum
      ((Nat.lt_pow_succ_log_self (by norm_num : 1 < 4) _).le.trans
        (Nat.pow_le_pow_right (by omega) (Finset.mem_filter.mp hb).2))).trans
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))

/-- Corollary of `exists_rigidity_scale_bounds_of_spikyRank_le` instantiated at
`r = spikyRank A`. -/
theorem sum_sqrt_mul_rigidity_le_spikyRank {m n K : Type*} [Fintype m] [Fintype n] [Field K]
    (A : Matrix m n K) (K_scales : ℕ) :
    ∃ (R S : ℕ → ℕ),
      (∀ k, A.rigidity (R k) ≤ S k) ∧
      (∀ k, 2 ^ (k + 1) * R k ≤ spikyRank A * (Fintype.card m + Fintype.card n)) ∧
      (∀ k, 2 * S k ≤ 2 ^ k * spikyRank A * (Fintype.card m + Fintype.card n)) ∧
      (∑ k ∈ Finset.range K_scales, Real.sqrt ((R k : ℝ) * (A.rigidity (R k) : ℝ))) ≤
        (spikyRank A : ℝ) * ((Fintype.card m + Fintype.card n : ℕ) : ℝ) :=
  exists_rigidity_scale_bounds_of_spikyRank_le le_rfl K_scales

/-- **Square-matrix dyadic rigidity window (`k ∈ [Nat.log 2 r + 2, K_hi)`).**
For any square matrix `A : Matrix m m K` and `K_hi ≤ Nat.log 2 |m|`, packages the per-scale
target-rank/sparsity estimates `2 * R k ≤ |m|`, `S k ≤ 2 ^ k * spikyRank A * |m|`, and the
restricted-window sum bound
`∑ k ∈ Ico (L + 2) K_hi, √(R k * A.rigidity (R k)) ≤ 2 * spikyRank A * |m|`. -/
private theorem exists_dyadic_rigidity_window {m K : Type*} [Fintype m] [Field K]
    (A : Matrix m m K) {K_hi : ℕ} (hK_hi : K_hi ≤ Nat.log 2 (Fintype.card m)) :
    let L := Nat.log 2 (spikyRank A)
    ∃ (R S : ℕ → ℕ),
      (∀ k, A.rigidity (R k) ≤ S k) ∧
      (∀ k, L + 2 ≤ k → 2 * R k ≤ Fintype.card m) ∧
      (∀ k, S k ≤ 2 ^ k * spikyRank A * Fintype.card m) ∧
      (∑ k ∈ Finset.Ico (L + 2) K_hi, Real.sqrt ((R k : ℝ) * (A.rigidity (R k) : ℝ))) ≤
        2 * (spikyRank A : ℝ) * (Fintype.card m : ℝ) := by
  intro L
  obtain ⟨R, S, hRS, hR, hS, hsum⟩ :=
    sum_sqrt_mul_rigidity_le_spikyRank A (Nat.log 2 (Fintype.card m))
  refine ⟨R, S, hRS, fun k hk => ?_, fun k => by linarith [hS k], ?_⟩
  · have hRk : 2 ^ k * R k ≤ spikyRank A * Fintype.card m := by
      have h := hR k
      rw [pow_succ'] at h
      linarith
    have hmul : 2 ^ (L + 1) * (2 * R k) ≤ 2 ^ (L + 1) * Fintype.card m :=
      calc 2 ^ (L + 1) * (2 * R k) = 2 ^ (L + 2) * R k := by
            rw [pow_succ]
            ring
        _ ≤ 2 ^ k * R k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hk)
        _ ≤ spikyRank A * Fintype.card m := hRk
        _ ≤ 2 ^ (L + 1) * Fintype.card m :=
            Nat.mul_le_mul_right _ (Nat.lt_pow_succ_log_self (by norm_num) (spikyRank A)).le
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  · refine (Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hk => Finset.mem_range.mpr ((Finset.mem_Ico.mp hk).2.trans_le hK_hi))
      fun _ _ _ => Real.sqrt_nonneg _).trans (hsum.trans_eq ?_)
    push_cast
    ring

/-! ### `Ω(log |m|)` Hadamard lower bound via multi-scale rigidity -/

section HadamardLowerBound

private theorem natLog_le_six_mul_spikyRank_of_rigidity {m K : Type*} [Fintype m] [Field K]
    {H : Matrix m m K} (hr0 : H.rigidity 0 = Fintype.card m ^ 2)
    (hrig : ∀ r : ℕ, 1 ≤ r → 2 * r ≤ Fintype.card m → Fintype.card m ^ 2 ≤ 4 * r * H.rigidity r) :
    Nat.log 2 (Fintype.card m) ≤ 6 * spikyRank H := by
  set N := Fintype.card m with hN_def
  set n := Nat.log 2 N with hn_def
  set r := spikyRank H with hr_def
  by_cases hn0 : n = 0
  · omega
  have hN_ne : N ≠ 0 := fun h0 => hn0 (by rw [hn_def, h0, Nat.log_zero_right])
  have hpow_le_N : 2 ^ n ≤ N := Nat.pow_log_le_self 2 hN_ne
  have hN_pos : 0 < N := Nat.pos_of_ne_zero hN_ne
  have hr_pos : 1 ≤ r := by_contra fun hlt => by
    have hH0 : H = 0 := spikyRank_eq_zero_iff.mp (by omega)
    rw [hH0, Matrix.rigidity_eq_zero_iff.mpr (by simp)] at hr0
    nlinarith
  set L := Nat.log 2 r
  have hL_le : L + 1 ≤ r := by nat_log
  by_cases hsmall : n ≤ 2 * L + 2
  · omega
  obtain ⟨R, S, hRS, hR2, hSk, hsum⟩ :=
    exists_dyadic_rigidity_window H (K_hi := n - L) (Nat.sub_le n L)
  have hterm : ∀ k ∈ Finset.Ico (L + 2) (n - L),
      (N : ℝ) / 2 ≤ Real.sqrt ((R k : ℝ) * (H.rigidity (R k) : ℝ)) := fun k hk => by
    obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Ico.mp hk
    have hSk_lt : S k < N ^ 2 :=
      (hSk k).trans_lt ((Nat.mul_lt_mul_of_pos_right (by nat_log : 2 ^ k * r < N) hN_pos).trans_eq
        (sq N).symm)
    have hRk_pos : 1 ≤ R k := by_contra fun h0 => by
      have : N ^ 2 ≤ S k := by
        rw [← hr0, ← show R k = 0 by omega]
        exact hRS k
      omega
    exact Real.le_sqrt_of_sq_le (by cast_linarith [hrig (R k) hRk_pos (hR2 k hk_lo)])
  have hsum_ge : ((n - L - (L + 2) : ℕ) : ℝ) * ((N : ℝ) / 2) ≤ 2 * (r : ℝ) * (N : ℝ) := by
    refine le_trans ?_ ((Finset.sum_le_sum hterm).trans hsum)
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hdiff : n - L - (L + 2) ≤ 4 * r := by
    have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    exact_mod_cast (show ((n - L - (L + 2) : ℕ) : ℝ) ≤ ((4 * r : ℕ) : ℝ) by
      push_cast
      nlinarith)
  omega

/-- **Unconditional `Ω(log |m|)` spiky-rank lower bound for generalized Hadamard matrices** over
`ℝ` or `ℂ` (`[RCLike K]`): `Nat.log 2 |m| ≤ 6 * spikyRank H`. -/
theorem IsHadamard.natLog_le_six_mul_spikyRank {m K : Type*} [Fintype m] [DecidableEq m]
    [RCLike K] {H : Matrix m m K} (hH : H.IsHadamard) :
    Nat.log 2 (Fintype.card m) ≤ 6 * spikyRank H :=
  natLog_le_six_mul_spikyRank_of_rigidity hH.rigidity_zero
    (fun _ hr0 hr => hH.card_sq_le_four_mul_rigidity hr0 hr)

/-- **Unconditional `Ω(log |m|)` spiky-rank lower bound for `±1` Hadamard matrices** over every
characteristic-zero field `K` with trivial `star`: `Nat.log 2 |m| ≤ 6 * spikyRank H`. -/
theorem IsHadamard.natLog_le_six_mul_spikyRank_of_trivialStar {m K : Type*} [Fintype m]
    [DecidableEq m] [Field K] [CharZero K] [StarRing K] [TrivialStar K]
    {H : Matrix m m K} (hH : H.IsHadamard) :
    Nat.log 2 (Fintype.card m) ≤ 6 * spikyRank H :=
  natLog_le_six_mul_spikyRank_of_rigidity hH.rigidity_zero
    (fun _ hr0 hr => hH.card_sq_le_four_mul_rigidity_of_trivialStar hr0 hr)

/-- **Unconditional `Ω(n)` spiky-rank lower bound for `2 ^ n × 2 ^ n` generalized Hadamard
matrices** over `ℝ` or `ℂ` (`[RCLike K]`): `n ≤ 6 * spikyRank H`. -/
theorem IsHadamard.n_le_six_mul_spikyRank {m K : Type*} [Fintype m] [DecidableEq m]
    [RCLike K] {n : ℕ} (hm : Fintype.card m = 2 ^ n) {H : Matrix m m K} (hH : H.IsHadamard) :
    n ≤ 6 * spikyRank H := by
  have h := IsHadamard.natLog_le_six_mul_spikyRank hH
  rwa [hm, Nat.log_pow (by norm_num)] at h

/-- **Unconditional `Ω(n)` spiky-rank lower bound for `2 ^ n × 2 ^ n` `±1` Hadamard matrices**
over every characteristic-zero field `K` with trivial `star`: `n ≤ 6 * spikyRank H`. -/
theorem IsHadamard.n_le_six_mul_spikyRank_of_trivialStar {m K : Type*} [Fintype m]
    [DecidableEq m] [Field K] [CharZero K] [StarRing K] [TrivialStar K]
    {n : ℕ} (hm : Fintype.card m = 2 ^ n) {H : Matrix m m K} (hH : H.IsHadamard) :
    n ≤ 6 * spikyRank H := by
  have h := IsHadamard.natLog_le_six_mul_spikyRank_of_trivialStar hH
  rwa [hm, Nat.log_pow (by norm_num)] at h

/-- **Unconditional `Ω(n)` spiky-rank lower bound for Sylvester–Hadamard matrices** over every
characteristic-zero field `K` (including `ℚ`, `ℝ`, `ℂ`, `ℚ(i)`, `ℚ_p`, etc.):
`n ≤ 6 * spikyRank (sylvesterHadamard K n)`. -/
theorem sylvesterHadamard_spikyRank_ge (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    n ≤ 6 * spikyRank (sylvesterHadamard K n) := by
  let _ : StarRing K := starRingOfComm
  let _ : TrivialStar K := ⟨fun _ => rfl⟩
  exact IsHadamard.n_le_six_mul_spikyRank_of_trivialStar (Fintype.card_fin (2 ^ n))
    (isHadamard_sylvesterHadamard K n)

end HadamardLowerBound

end Cslib.ForMathlib.Matrix
