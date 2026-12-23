/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.Data.Fin.Prefix
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Tactic.SumRing -- shake: keep

/-!
# Partial-Transpose, Realignment, and Crossing-Split Triality

This module defines bipartite partial transposition (`partialTransposeRight`,
`partialTransposeLeft`), Choi–Liouville realignment (`realign`), the bipartite swap matrix
(`swapMatrix`), and row-major vectorization (`vecMat`), establishes the rank-1 partial-transpose
barrier for `SWAP`, and proves the exact four-way algebraic equivalence between asymmetric two-cut
transpose decompositions and their partial-transpose, realignment, and residual-operator forms.

## Main definitions

* `Cslib.Matrix.PartialTransposeCrossing.partialTransposeRight`,
  `Cslib.Matrix.PartialTransposeCrossing.partialTransposeLeft`: right- and left-factor partial
  transposes of a bipartite matrix.
* `Cslib.Matrix.PartialTransposeCrossing.realign`: Choi–Liouville realignment.
* `Cslib.Matrix.PartialTransposeCrossing.swapMatrix`: bipartite swap matrix on `ι × ι`.
* `Cslib.Matrix.PartialTransposeCrossing.vecMat`: row-major matrix vectorization.
* `Cslib.Matrix.PartialTransposeCrossing.TransposeSplit`,
  `Cslib.Matrix.PartialTransposeCrossing.HasTransposeSplit`,
  `Cslib.Matrix.PartialTransposeCrossing.HasPartialTransposeSplit`,
  `Cslib.Matrix.PartialTransposeCrossing.HasRealignSwapSplit`: the three crossing-split forms.
* `Cslib.Matrix.PartialTransposeCrossing.transposeResidual`: elementary-operator residual map
  `M ↦ Mᵀ - ∑ α, U α * M * V α`.

## Main results

* `Cslib.Matrix.PartialTransposeCrossing.rank_partialTransposeRight_swapMatrix`:
  the partial transpose of `SWAP` has rank `1` over every field and nonempty finite index type.
* `Cslib.Matrix.PartialTransposeCrossing.hasPartialTransposeSplit_iff_hasTransposeSplit`,
  `Cslib.Matrix.PartialTransposeCrossing.hasPartialTransposeSplit_iff_hasRealignSwapSplit`,
  `Cslib.Matrix.PartialTransposeCrossing.hasTransposeSplit_iff_hasRealignSwapSplit`,
  `Cslib.Matrix.PartialTransposeCrossing.hasTransposeSplit_iff_exists_residual_finrank_le`:
  exact algebraic equivalence among all four crossing-rank formulations over any field.

## Implementation notes

Entrywise identities are normalized via `@[simp]` lemmas (`partialTransposeRight_apply`,
`realign_apply`, `swapMatrix_apply`, `vecMat_apply`), while rank factorizations reuse
`Matrix.exists_eq_mul_rank` from `CslibFrontier/Foundations/LinearAlgebra/Matrix/Rank.lean` padded
via `Fin.sum_pad_zero` from `CslibFrontier/Foundations/Data/Fin/Prefix.lean`.
-/

public section

namespace Cslib.Matrix.PartialTransposeCrossing

open Finset
open scoped BigOperators Kronecker _root_.Matrix

/-! ### Section 1: Partial transpose, realignment, swap matrix, and rank-1 barrier -/

section Operators

variable {ι κ R : Type*}

/-- Right-factor partial transpose of a bipartite matrix:
`(partialTransposeRight Z) (i, j) (i', j') = Z (i, j') (i', j)`. -/
@[expose] def partialTransposeRight (Z : Matrix (ι × κ) (ι × κ) R) :
    Matrix (ι × κ) (ι × κ) R :=
  Matrix.of fun p q => Z (p.1, q.2) (q.1, p.2)

/-- Left-factor partial transpose of a bipartite matrix:
`(partialTransposeLeft Z) (i, j) (i', j') = Z (i', j) (i, j')`. -/
@[expose] def partialTransposeLeft (Z : Matrix (ι × κ) (ι × κ) R) :
    Matrix (ι × κ) (ι × κ) R :=
  Matrix.of fun p q => Z (q.1, p.2) (p.1, q.2)

/-- Choi–Liouville realignment of a bipartite matrix:
`(realign Z) (a, c) (b, e) = Z (a, b) (c, e)`. -/
@[expose] def realign (Z : Matrix (κ × ι) (ι × κ) R) :
    Matrix (κ × ι) (ι × κ) R :=
  Matrix.of fun p q => Z (p.1, q.1) (p.2, q.2)

/-- Bipartite swap matrix on `ι × ι`:
`swapMatrix R ι (i, j) (i', j') = 1` iff `i = j' ∧ j = i'`. -/
@[expose] def swapMatrix (R : Type*) [Zero R] [One R] (ι : Type*) [DecidableEq ι] :
    Matrix (ι × ι) (ι × ι) R :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- Row-major vectorization of a matrix `A : Matrix ι κ R` into `(ι × κ) → R`. -/
@[expose] def vecMat (A : Matrix ι κ R) : (ι × κ) → R :=
  fun p => A p.1 p.2

@[simp] theorem partialTransposeRight_apply (Z : Matrix (ι × κ) (ι × κ) R)
    (p q : ι × κ) :
    partialTransposeRight Z p q = Z (p.1, q.2) (q.1, p.2) := rfl

@[simp] theorem partialTransposeLeft_apply (Z : Matrix (ι × κ) (ι × κ) R)
    (p q : ι × κ) :
    partialTransposeLeft Z p q = Z (q.1, p.2) (p.1, q.2) := rfl

theorem partialTransposeLeft_eq_transpose_partialTransposeRight (Z : Matrix (ι × κ) (ι × κ) R) :
    partialTransposeLeft Z = (partialTransposeRight Z)ᵀ := rfl

theorem partialTransposeRight_kronecker [Mul R] (A : Matrix ι ι R) (B : Matrix κ κ R) :
    partialTransposeRight (A ⊗ₖ B) = A ⊗ₖ Bᵀ := rfl

@[simp] theorem partialTransposeLeft_sub [Sub R] (A B : Matrix (ι × κ) (ι × κ) R) :
    partialTransposeLeft (A - B) = partialTransposeLeft A - partialTransposeLeft B := rfl

@[simp] theorem partialTransposeLeft_smul {S : Type*} [SMul S R] (c : S)
    (A : Matrix (ι × κ) (ι × κ) R) :
    partialTransposeLeft (c • A) = c • partialTransposeLeft A := rfl

theorem partialTransposeLeft_sum {α : Type*} [AddCommMonoid R] (s : Finset α)
    (f : α → Matrix (ι × κ) (ι × κ) R) :
    partialTransposeLeft (∑ a ∈ s, f a) = ∑ a ∈ s, partialTransposeLeft (f a) := by
  ext p q
  simp only [partialTransposeLeft_apply, Matrix.sum_apply]

@[simp] theorem realign_apply (Z : Matrix (κ × ι) (ι × κ) R)
    (p : κ × ι) (q : ι × κ) :
    realign Z p q = Z (p.1, q.1) (p.2, q.2) := rfl

@[simp] theorem swapMatrix_apply [Zero R] [One R] [DecidableEq ι] (p q : ι × ι) :
    swapMatrix R ι p q = if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := rfl

@[simp] theorem vecMat_apply (A : Matrix ι κ R) (p : ι × κ) :
    vecMat A p = A p.1 p.2 := rfl

@[simp] theorem partialTransposeRight_partialTransposeRight (Z : Matrix (ι × κ) (ι × κ) R) :
    partialTransposeRight (partialTransposeRight Z) = Z := rfl

theorem partialTransposeRight_involutive :
    Function.Involutive (partialTransposeRight (ι := ι) (κ := κ) (R := R)) :=
  partialTransposeRight_partialTransposeRight

@[simp] theorem realign_realign (Z : Matrix (κ × ι) (ι × κ) R) :
    realign (realign Z) = Z := rfl

theorem realign_involutive :
    Function.Involutive (realign (ι := ι) (κ := κ) (R := R)) :=
  realign_realign

@[simp] theorem partialTransposeRight_zero [Zero R] :
    partialTransposeRight (0 : Matrix (ι × κ) (ι × κ) R) = 0 := rfl

@[simp] theorem partialTransposeRight_add [Add R] (A B : Matrix (ι × κ) (ι × κ) R) :
    partialTransposeRight (A + B) = partialTransposeRight A + partialTransposeRight B := rfl

@[simp] theorem partialTransposeRight_sub [Sub R] (A B : Matrix (ι × κ) (ι × κ) R) :
    partialTransposeRight (A - B) = partialTransposeRight A - partialTransposeRight B := rfl

@[simp] theorem partialTransposeRight_neg [Neg R] (A : Matrix (ι × κ) (ι × κ) R) :
    partialTransposeRight (-A) = -partialTransposeRight A := rfl

@[simp] theorem partialTransposeRight_smul {S : Type*} [SMul S R] (c : S)
    (A : Matrix (ι × κ) (ι × κ) R) :
    partialTransposeRight (c • A) = c • partialTransposeRight A := rfl

theorem partialTransposeRight_sum {α : Type*} [AddCommMonoid R] (s : Finset α)
    (f : α → Matrix (ι × κ) (ι × κ) R) :
    partialTransposeRight (∑ a ∈ s, f a) = ∑ a ∈ s, partialTransposeRight (f a) := by
  ext p q
  simp only [partialTransposeRight_apply, Matrix.sum_apply]

@[simp] theorem partialTransposeRight_one [Zero R] [One R] [DecidableEq ι] [DecidableEq κ] :
    partialTransposeRight (1 : Matrix (ι × κ) (ι × κ) R) = 1 := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [partialTransposeRight_apply, Matrix.one_apply, Prod.mk.injEq, eq_comm (a := j')]

@[simp] theorem partialTransposeLeft_one [Zero R] [One R] [DecidableEq ι] [DecidableEq κ] :
    partialTransposeLeft (1 : Matrix (ι × κ) (ι × κ) R) = 1 := by
  rw [partialTransposeLeft_eq_transpose_partialTransposeRight, partialTransposeRight_one,
    Matrix.transpose_one]

theorem partialTransposeRight_trace [Fintype ι] [Fintype κ] [AddCommMonoid R]
    (Z : Matrix (ι × κ) (ι × κ) R) :
    (partialTransposeRight Z).trace = Z.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, partialTransposeRight_apply]

theorem partialTransposeRight_transpose (Z : Matrix (ι × κ) (ι × κ) R) :
    (partialTransposeRight Z)ᵀ = partialTransposeRight Zᵀ := rfl

theorem partialTransposeRight_conjTranspose [Star R] (Z : Matrix (ι × κ) (ι × κ) R) :
    (partialTransposeRight Z)ᴴ = partialTransposeRight Zᴴ := rfl

theorem isHermitian_partialTransposeRight [Star R] {Z : Matrix (ι × κ) (ι × κ) R}
    (hZ : Z.IsHermitian) : (partialTransposeRight Z).IsHermitian := by
  rw [Matrix.IsHermitian, partialTransposeRight_conjTranspose, hZ.eq]

@[simp] theorem realign_zero [Zero R] :
    realign (0 : Matrix (κ × ι) (ι × κ) R) = 0 := rfl

@[simp] theorem realign_add [Add R] (A B : Matrix (κ × ι) (ι × κ) R) :
    realign (A + B) = realign A + realign B := rfl

@[simp] theorem realign_sub [Sub R] (A B : Matrix (κ × ι) (ι × κ) R) :
    realign (A - B) = realign A - realign B := rfl

@[simp] theorem realign_neg [Neg R] (A : Matrix (κ × ι) (ι × κ) R) :
    realign (-A) = -realign A := rfl

@[simp] theorem realign_smul {S : Type*} [SMul S R] (c : S)
    (A : Matrix (κ × ι) (ι × κ) R) :
    realign (c • A) = c • realign A := rfl

theorem realign_sum {α : Type*} [AddCommMonoid R] (s : Finset α)
    (f : α → Matrix (κ × ι) (ι × κ) R) :
    realign (∑ a ∈ s, f a) = ∑ a ∈ s, realign (f a) := by
  ext p q
  simp only [realign_apply, Matrix.sum_apply]

theorem swapMatrix_transpose [Zero R] [One R] [DecidableEq ι] :
    (swapMatrix R ι)ᵀ = swapMatrix R ι := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [Matrix.transpose_apply, swapMatrix_apply, eq_comm (a := i'), eq_comm (a := j'),
    and_comm]

theorem swapMatrix_conjTranspose [NonAssocSemiring R] [StarRing R] [DecidableEq ι] :
    (swapMatrix R ι)ᴴ = swapMatrix R ι := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [Matrix.conjTranspose_apply, swapMatrix_apply, apply_ite star, star_one, star_zero,
    eq_comm (a := i'), eq_comm (a := j'), and_comm]

theorem swapMatrix_mul_self [Semiring R] [Fintype ι] [DecidableEq ι] :
    swapMatrix R ι * swapMatrix R ι = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type_right, ite_and, mul_ite,
    eq_comm (a := a), eq_comm (a := b)]

/-- The partial transpose of `SWAP` is the rank-one outer product `vec(1) * vec(1)ᵀ`. -/
theorem partialTransposeRight_swapMatrix_eq_vecMulVec_one [Semiring R] [DecidableEq ι] :
    partialTransposeRight (swapMatrix R ι) =
      Matrix.vecMulVec (vecMat (1 : Matrix ι ι R)) (vecMat (1 : Matrix ι ι R)) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  by_cases hi : i = j <;> by_cases hj : i' = j' <;> simp [Matrix.vecMulVec_apply, hi, hj, eq_comm]

/-- Sum of `r` outer products has matrix rank at most `r`. -/
private theorem rank_sum_vecMulVec_le {m n K : Type*} [Finite n] [Field K] {r : ℕ}
    (u : Fin r → m → K) (v : Fin r → n → K) :
    (∑ α : Fin r, Matrix.vecMulVec (u α) (v α)).rank ≤ r := by
  cases nonempty_fintype n
  rw [show (∑ α : Fin r, Matrix.vecMulVec (u α) (v α)) =
      Matrix.of (fun i α => u α i) * Matrix.of (fun α j => v α j) from
    Matrix.ext fun i j => by
      simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.of_apply]]
  exact (Matrix.rank_mul_le_left _ _).trans
    (by simpa using Matrix.rank_le_card_width (Matrix.of (fun i (α : Fin r) => u α i)))

/-- Rank of a nonzero outer product `vecMulVec u v` over a field is `1`. -/
private theorem rank_vecMulVec_of_ne_zero {m n K : Type*} [Finite n] [Field K]
    {u : m → K} {v : n → K} (hu : u ≠ 0) (hv : v ≠ 0) :
    (Matrix.vecMulVec u v).rank = 1 := by
  classical
  cases nonempty_fintype n
  refine le_antisymm (by simpa using rank_sum_vecMulVec_le (fun _ : Fin 1 => u) (fun _ => v))
    (Nat.pos_of_ne_zero fun h0 => ?_)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  exact mul_ne_zero hi hj (congrFun (congrFun (Matrix.rank_eq_zero_iff.mp h0) i) j)

/-- **Rank-1 partial-transpose barrier for `SWAP`**: for any nonempty finite index type `ι`
and any field `K`, `partialTransposeRight (swapMatrix K ι)` has matrix rank `1`. -/
theorem rank_partialTransposeRight_swapMatrix {K : Type*} [Field K]
    [Finite ι] [DecidableEq ι] [Nonempty ι] :
    (partialTransposeRight (swapMatrix K ι)).rank = 1 := by
  rw [partialTransposeRight_swapMatrix_eq_vecMulVec_one]
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hne : vecMat (1 : Matrix ι ι K) ≠ 0 := fun h =>
    one_ne_zero (α := K) (by simpa using congrFun h (i, i))
  exact rank_vecMulVec_of_ne_zero hne hne

/-- The naive partial-transpose decomposition `SWAP = Z^{T₂} + W` collapses to `rank Z = 1`
and `W = 0` for every dimension `d ≥ 1` and every field `K`. -/
theorem exists_swapMatrix_eq_partialTransposeRight_rank_one {K : Type*} [Field K]
    {d : ℕ} (hd : 1 ≤ d) :
    ∃ Z : Matrix (Fin d × Fin d) (Fin d × Fin d) K,
      Z.rank = 1 ∧ swapMatrix K (Fin d) = partialTransposeRight Z := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact ⟨partialTransposeRight (swapMatrix K (Fin d)), rank_partialTransposeRight_swapMatrix, rfl⟩

end Operators

/-! ### Section 2: Standalone transpose split and exact algebraic triality -/

section Triality

/-- Explicit witness for an asymmetric `(RA, RB)` two-cut transpose decomposition:
`Mᵀ = ∑ α, leftMat α * M * rightMat α + ∑ β, ((traceIn β)ᵀ * M).trace • traceOut β`
for all `M : Matrix (Fin dY) (Fin dX) R`. -/
structure TransposeSplit (R : Type*) [CommRing R] (dX dY RA RB : ℕ) where
  /-- Left multiplication matrices `U_α` in the first cut. -/
  leftMat : Fin RA → Matrix (Fin dX) (Fin dY) R
  /-- Right multiplication matrices `V_α` in the first cut. -/
  rightMat : Fin RA → Matrix (Fin dX) (Fin dY) R
  /-- Output matrices `P_β` in the second (trace-projection) cut. -/
  traceOut : Fin RB → Matrix (Fin dX) (Fin dY) R
  /-- Input dual matrices `Q_β` in the second (trace-projection) cut. -/
  traceIn : Fin RB → Matrix (Fin dY) (Fin dX) R
  /-- The transpose identity holds for every `dY × dX` matrix `M`. -/
  transpose_eq : ∀ M : Matrix (Fin dY) (Fin dX) R,
    Mᵀ = (∑ α : Fin RA, leftMat α * M * rightMat α) +
      ∑ β : Fin RB, ((traceIn β)ᵀ * M).trace • traceOut β

/-- Existence of an asymmetric `(RA, RB)` two-cut transpose decomposition over `R`. -/
@[expose] def HasTransposeSplit (R : Type*) [CommRing R] (dX dY RA RB : ℕ) : Prop :=
  Nonempty (TransposeSplit R dX dY RA RB)

/-- Existence of a partial-transpose crossing decomposition `X + Y^{T₂} = 1` with
`X.rank ≤ RA` and `Y.rank ≤ RB`. -/
@[expose] def HasPartialTransposeSplit (K : Type*) [Field K] (dX dY RA RB : ℕ) : Prop :=
  ∃ X Y : Matrix (Fin dX × Fin dY) (Fin dX × Fin dY) K,
    X.rank ≤ RA ∧ Y.rank ≤ RB ∧ X + partialTransposeRight Y = 1

/-- Existence of a Choi–SWAP realignment decomposition `X + realign Z = SWAP` with
`X.rank ≤ RA` and `Z.rank ≤ RB`. -/
@[expose] def HasRealignSwapSplit (K : Type*) [Field K] (d RA RB : ℕ) : Prop :=
  ∃ X Z : Matrix (Fin d × Fin d) (Fin d × Fin d) K,
    X.rank ≤ RA ∧ Z.rank ≤ RB ∧ X + realign Z = swapMatrix K (Fin d)

/-- The elementary-operator residual map `M ↦ Mᵀ - ∑ α, U α * M * V α`. -/
@[expose] def transposeResidual {R : Type*} [CommRing R] {dX dY RA : ℕ}
    (U V : Fin RA → Matrix (Fin dX) (Fin dY) R) :
    Matrix (Fin dY) (Fin dX) R →ₗ[R] Matrix (Fin dX) (Fin dY) R where
  toFun M := Mᵀ - ∑ α : Fin RA, U α * M * V α
  map_add' M N := by
    simp only [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
    abel
  map_smul' c M := by
    simp only [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum,
      RingHom.id_apply, smul_sub]

@[simp] theorem transposeResidual_apply {R : Type*} [CommRing R] {dX dY RA : ℕ}
    (U V : Fin RA → Matrix (Fin dX) (Fin dY) R) (M : Matrix (Fin dY) (Fin dX) R) :
    transposeResidual U V M = Mᵀ - ∑ α : Fin RA, U α * M * V α := rfl

/-- Entrywise characterization of `TransposeSplit`. -/
theorem transpose_eq_iff_entry {R : Type*} [CommRing R] {dX dY RA RB : ℕ}
    (U V : Fin RA → Matrix (Fin dX) (Fin dY) R)
    (P : Fin RB → Matrix (Fin dX) (Fin dY) R) (Q : Fin RB → Matrix (Fin dY) (Fin dX) R) :
    (∀ M : Matrix (Fin dY) (Fin dX) R,
      Mᵀ = (∑ α : Fin RA, U α * M * V α) + ∑ β : Fin RB, ((Q β)ᵀ * M).trace • P β) ↔
    (∀ (i i' : Fin dX) (j j' : Fin dY),
      (∑ α : Fin RA, U α i j * V α i' j') + (∑ β : Fin RB, P β i j' * Q β j i') =
        if i = i' ∧ j = j' then 1 else 0) := by
  constructor
  · intro h i i' j j'
    simpa [Matrix.mul_apply, Matrix.trace, Matrix.single_apply, ite_and, mul_ite, ite_mul,
      mul_comm (Q _ _ _), eq_comm (a := i'), and_comm] using
      congrFun (congrFun (h (Matrix.single j i' 1)).symm i) j'
  · intro hentry M
    ext i j'
    rw [show ((∑ α : Fin RA, U α * M * V α) + ∑ β : Fin RB, ((Q β)ᵀ * M).trace • P β) i j' =
        ∑ i' : Fin dX, ∑ j : Fin dY, M j i' *
          ((∑ α : Fin RA, U α i j * V α i' j') + ∑ β : Fin RB, P β i j' * Q β j i') by
      sum_ring [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.trace, Matrix.diag_apply, Matrix.transpose_apply]]
    simp [hentry, ite_and, mul_ite]

/-- A matrix over a field of rank at most `r` factors as `C * D` through `Fin r`. -/
private theorem exists_mul_factor_of_rank_le {m n K : Type*} [Finite n] [Field K]
    {A : Matrix m n K} {r : ℕ} (hr : A.rank ≤ r) :
    ∃ (C : Matrix m (Fin r) K) (D : Matrix (Fin r) n K), A = C * D := by
  obtain ⟨C₀, D₀, hA⟩ := Matrix.exists_eq_mul_rank A
  refine ⟨Matrix.of fun i (k : Fin r) => if hk : (k : ℕ) < A.rank then C₀ i ⟨k.val, hk⟩ else 0,
    Matrix.of fun (k : Fin r) j => if hk : (k : ℕ) < A.rank then D₀ ⟨k.val, hk⟩ j else 0, ?_⟩
  ext i j
  conv_lhs => rw [hA]
  simpa +contextual [Matrix.mul_apply, dite_mul, mul_dite] using
    (Fin.sum_pad_zero hr fun k : Fin A.rank => C₀ i k * D₀ k j).symm

section FieldTriality

variable {K : Type*} [Field K] {d dX dY RA RB : ℕ}

/-- Symmetry of partial-transpose crossing splits under swapping the two rank budgets. -/
theorem hasPartialTransposeSplit_comm :
    HasPartialTransposeSplit K dX dY RA RB ↔ HasPartialTransposeSplit K dX dY RB RA := by
  have hsym {a b : ℕ} :
      HasPartialTransposeSplit K dX dY a b → HasPartialTransposeSplit K dX dY b a
    | ⟨X, Y, hX, hY, hEq⟩ => ⟨Y, X, hY, hX, by
        simpa [add_comm] using congrArg partialTransposeRight hEq⟩
  exact ⟨hsym, hsym⟩

/-- **Triality (1 ↔ 2)**: over any field `K`, a partial-transpose crossing split
`X + Y^{T₂} = 1` with `rank X ≤ RA`, `rank Y ≤ RB` is equivalent to an asymmetric
`(RA, RB)` two-cut transpose decomposition. -/
theorem hasPartialTransposeSplit_iff_hasTransposeSplit :
    HasPartialTransposeSplit K dX dY RA RB ↔ HasTransposeSplit K dX dY RA RB := by
  constructor
  · rintro ⟨X, Y, hX, hY, hEq⟩
    obtain ⟨CX, DX, rfl⟩ := exists_mul_factor_of_rank_le hX
    obtain ⟨CY, DY, rfl⟩ := exists_mul_factor_of_rank_le hY
    refine ⟨⟨fun α => Matrix.of fun i j => CX (i, j) α,
      fun α => Matrix.of fun i' j' => DX α (i', j'),
      fun β => Matrix.of fun i j => CY (i, j) β,
      fun β => Matrix.of fun j' i' => DY β (i', j'),
      (transpose_eq_iff_entry ..).mpr fun i i' j j' => by
        simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hEq (i, j)) (i', j')⟩⟩
  · rintro ⟨⟨U, V, P, Q, hEq⟩⟩
    rw [transpose_eq_iff_entry] at hEq
    refine ⟨∑ α : Fin RA, Matrix.vecMulVec (vecMat (U α)) (vecMat (V α)),
      ∑ β : Fin RB, Matrix.vecMulVec (vecMat (P β)) (vecMat (Q β)ᵀ),
      rank_sum_vecMulVec_le _ _, rank_sum_vecMulVec_le _ _, ?_⟩
    ext ⟨i, j⟩ ⟨i', j'⟩
    simpa [Matrix.one_apply, Matrix.vecMulVec_apply] using hEq i i' j j'

/-- **Triality (1 ↔ 3)**: over any field `K`, a partial-transpose crossing split
`X + Y^{T₂} = 1` on `Fin d × Fin d` is equivalent to a Choi–SWAP realignment split
`X' + realign Z = swapMatrix K (Fin d)` with the same rank bounds `(RA, RB)`. -/
theorem hasPartialTransposeSplit_iff_hasRealignSwapSplit :
    HasPartialTransposeSplit K d d RA RB ↔ HasRealignSwapSplit K d RA RB := by
  refine ⟨fun ⟨X, Y, hX, hY, hEq⟩ => ⟨X.submatrix Prod.swap id, (Y.submatrix id Prod.swap)ᵀ,
      (Matrix.rank_submatrix_le_of_finite_width ..).trans hX,
      (Matrix.rank_transpose _).le.trans ((Matrix.rank_submatrix_le_of_finite_width ..).trans hY),
      (congrArg (·.submatrix Prod.swap id) hEq).trans ?_⟩,
    fun ⟨X', Z, hX', hZ, hEq⟩ => ⟨X'.submatrix Prod.swap id, Zᵀ.submatrix id Prod.swap,
      (Matrix.rank_submatrix_le_of_finite_width ..).trans hX',
      (Matrix.rank_submatrix_le_of_finite_width ..).trans ((Matrix.rank_transpose Z).le.trans hZ),
      (congrArg (·.submatrix Prod.swap id) hEq).trans ?_⟩⟩ <;>
  · ext ⟨i, j⟩ ⟨i', j'⟩
    simp [Matrix.one_apply, and_comm]

/-- **Triality (2 ↔ 3)**: over any field `K`, an asymmetric `(RA, RB)` transpose split is
equivalent to a Choi–SWAP realignment split with matching ranks. -/
theorem hasTransposeSplit_iff_hasRealignSwapSplit :
    HasTransposeSplit K d d RA RB ↔ HasRealignSwapSplit K d RA RB :=
  hasPartialTransposeSplit_iff_hasTransposeSplit.symm.trans
    hasPartialTransposeSplit_iff_hasRealignSwapSplit

/-- **Elementary-operator Calkin form (2 ↔ 4)**: over any field `K`,
`HasTransposeSplit K dX dY RA RB` holds iff there exist
`U, V : Fin RA → Matrix (Fin dX) (Fin dY) K` whose residual map
`M ↦ Mᵀ - ∑ α, U α * M * V α` has range dimension at most `RB`. -/
theorem hasTransposeSplit_iff_exists_residual_finrank_le :
    HasTransposeSplit K dX dY RA RB ↔
      ∃ U V : Fin RA → Matrix (Fin dX) (Fin dY) K,
        Module.finrank K (LinearMap.range (transposeResidual U V)) ≤ RB := by
  classical
  constructor
  · rintro ⟨⟨U, V, P, Q, hEq⟩⟩
    refine ⟨U, V, (Submodule.finrank_mono (s := LinearMap.range (transposeResidual U V))
      (t := Submodule.span K (Set.range P)) fun _ ⟨M, hM⟩ => ?_).trans
        ((finrank_span_le_card _).trans
          (by simpa [Set.toFinset_range P] using
            Finset.card_image_le (s := Finset.univ) (f := P)))⟩
    rw [← hM, transposeResidual_apply, hEq M, add_sub_cancel_left]
    exact Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)
  · rintro ⟨U, V, hr⟩
    rw [← hasPartialTransposeSplit_iff_hasTransposeSplit]
    let X : Matrix (Fin dX × Fin dY) (Fin dX × Fin dY) K :=
      ∑ α : Fin RA, Matrix.vecMulVec (vecMat (U α)) (vecMat (V α))
    let Y := 1 - partialTransposeRight X
    refine ⟨X, Y, rank_sum_vecMulVec_le _ _, ?_, by simp [Y]⟩
    let vecLin : Matrix (Fin dX) (Fin dY) K →ₗ[K] (Fin dX × Fin dY → K) :=
      { toFun := vecMat, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    rw [← Matrix.finrank_range_mulVecLin]
    refine (Submodule.finrank_mono (s := LinearMap.range Y.mulVecLin)
      (t := (LinearMap.range (transposeResidual U V)).map vecLin) fun _ ⟨v, hv⟩ => ?_).trans
        ((Submodule.finrank_map_le vecLin _).trans hr)
    refine ⟨transposeResidual U V (Matrix.of fun j i' => v (i', j)), ⟨_, rfl⟩, ?_⟩
    rw [← hv]
    ext ⟨i, j'⟩
    change vecMat (transposeResidual U V (Matrix.of fun j i' => v (i', j))) (i, j') =
      ((1 - partialTransposeRight X) *ᵥ v) (i, j')
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    sum_ring [vecMat_apply, transposeResidual_apply, Matrix.sub_apply, Matrix.transpose_apply,
      Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply, Pi.sub_apply, Matrix.mulVec, dotProduct,
      partialTransposeRight_apply, X, Matrix.vecMulVec_apply, Fintype.sum_prod_type]

end FieldTriality

end Triality

end Cslib.Matrix.PartialTransposeCrossing
