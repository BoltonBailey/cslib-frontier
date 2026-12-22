/-
Copyright (c) 2026 Karn Seth, Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.Layered

/-!
# General unlayered non-commutative ABPs, homogenization, and PIT

This file develops **matrix-form unlayered non-commutative ABPs** (`GeneralNoncommABP R X`),
their algebraic closure operations (`ofConst`, `ofVar`, `smul`, `add`, `mul`), degree-by-degree
homogenization to layered `NoncommABP`s (`GeneralNoncommABP.toNoncommABP`), and the resulting
Raz–Shpilka deterministic PIT and equivalence deciders ([RazShpilka2005]):

* `razShpilkaGeneralIsZero`, `razShpilkaGeneralEquiv` for `GeneralNoncommABP K (Fin n)`.

## Main definitions

* `Cslib.Circuits.Arithmetic.GeneralNoncommABP`: topologically ordered strictly upper-triangular
  matrix representation of an unlayered non-commutative ABP.
* `Cslib.Circuits.Arithmetic.GeneralNoncommABP.polynomial`, `constClosure`, `ofConst`, `ofVar`,
  `smul`, `add`, `mul`, `toNoncommABP`: semantics, algebraic combinators, and homogenization.
* `Cslib.Circuits.Arithmetic.razShpilkaGeneralIsZero`,
  `Cslib.Circuits.Arithmetic.razShpilkaGeneralEquiv`: deterministic PIT and equivalence deciders
  for `GeneralNoncommABP`.

## Main results

* `Cslib.Circuits.Arithmetic.GeneralNoncommABP.polynomial_add`, `polynomial_mul`,
  `coeff_polynomial_toNoncommABP`, `polynomial_eq_zero_iff`: correctness of combinators and
  degree-by-degree homogenization.

## Implementation notes

* Strict upper triangularity guarantees nilpotency (`E ^ (inner + 2) = 0`), so the all-pairs
  path-sum matrix `pathSum` and constant-edge closure `constClosure` are finite geometric sums
  characterized uniquely by the fixed-point equation `1 + E * S = S`
  (`eq_pathSum_of_eq_one_add_mul`).
* `GeneralNoncommABP.add` and `GeneralNoncommABP.mul` are built directly from the piecewise entry
  formulas `addEntry` and `mulEntry`, and expose `add_constWeight_apply`, `add_varWeight_apply`,
  `mul_constWeight_apply`, and `mul_varWeight_apply` for serialized polynomial-time modules.

## References

* [R. Raz and A. Shpilka, *Deterministic polynomial identity testing in non-commutative
  models*][RazShpilka2005]
-/

public section

namespace Cslib.Circuits.Arithmetic

open FreeAlgebra

/-! ### General (unlayered, non-homogeneous) non-commutative ABPs in matrix form -/

/-- A general (unlayered, non-homogeneous) non-commutative ABP over `R` and variables `X`,
represented in topological order with `inner + 2` vertices (`0` source, `1, …, inner` internal,
`Fin.last (inner + 1)` sink) and strictly upper-triangular constant and per-variable edge-weight
matrices. This matrix representation directly matches the serialized `GeneralNoncommABPData`
encoding used for polynomial-time identity testing and formula translation, complementing the
`LabelledBP` representation in
`CslibFrontier/Computability/Circuit/Arithmetic/Noncommutative/GeneralABP.lean`. -/
structure GeneralNoncommABP (R : Type*) [CommSemiring R] (X : Type*) where
  /-- Number of internal vertices (total vertices `inner + 2`). -/
  inner : ℕ
  /-- Strictly upper-triangular constant-term edge-weight matrix. -/
  constWeight : Matrix (Fin (inner + 2)) (Fin (inner + 2)) R
  /-- Strictly upper-triangular per-variable linear edge-weight matrices. -/
  varWeight : X → Matrix (Fin (inner + 2)) (Fin (inner + 2)) R
  /-- Strict upper triangularity of `constWeight`. -/
  constWeight_eq_zero : ∀ i j : Fin (inner + 2), j ≤ i → constWeight i j = 0
  /-- Strict upper triangularity of each `varWeight x`. -/
  varWeight_eq_zero : ∀ x (i j : Fin (inner + 2)), j ≤ i → varWeight x i j = 0

namespace GeneralNoncommABP

variable {R X : Type*} [CommSemiring R]

/-- Extensionality for `GeneralNoncommABP` from equal `inner`, `constWeight`, and `varWeight`. -/
theorem ext_fields {A B : GeneralNoncommABP R X} (hi : A.inner = B.inner)
    (hc : ∀ i j : Fin (A.inner + 2),
      A.constWeight i j = B.constWeight ⟨i.val, hi ▸ i.isLt⟩ ⟨j.val, hi ▸ j.isLt⟩)
    (hv : ∀ x i j,
      A.varWeight x i j = B.varWeight x ⟨i.val, hi ▸ i.isLt⟩ ⟨j.val, hi ▸ j.isLt⟩) :
    A = B := by
  rcases A with ⟨_, _, _, _, _⟩
  rcases B with ⟨_, _, _, _, _⟩
  cases hi
  congr 1
  · exact Matrix.ext hc
  · exact funext fun x => Matrix.ext (hv x)

/-- Affine-form label on edge `(i, j)` of a `GeneralNoncommABP`. -/
@[expose] noncomputable def edge [Fintype X] (A : GeneralNoncommABP R X)
    (i j : Fin (A.inner + 2)) : FreeAlgebra R X :=
  algebraMap R (FreeAlgebra R X) (A.constWeight i j) + ∑ x : X, A.varWeight x i j • ι R x

/-- Matrix of affine-form edge labels of a `GeneralNoncommABP`. -/
@[expose] noncomputable def edgeMatrix [Fintype X] (A : GeneralNoncommABP R X) :
    Matrix (Fin (A.inner + 2)) (Fin (A.inner + 2)) (FreeAlgebra R X) :=
  Matrix.of A.edge

/-- All-pairs path-sum matrix `∑_{r < inner + 2} edgeMatrix ^ r` of a `GeneralNoncommABP`. -/
@[expose] noncomputable def pathSum [Fintype X] (A : GeneralNoncommABP R X) :
    Matrix (Fin (A.inner + 2)) (Fin (A.inner + 2)) (FreeAlgebra R X) :=
  ∑ r ∈ Finset.range (A.inner + 2), A.edgeMatrix ^ r

/-- Non-commutative polynomial computed by a `GeneralNoncommABP` from source `0` to sink
`Fin.last (A.inner + 1)`. -/
@[expose] noncomputable def polynomial [Fintype X] (A : GeneralNoncommABP R X) :
    FreeAlgebra R X :=
  A.pathSum 0 (Fin.last (A.inner + 1))

/-- Transitive closure `∑_{r < inner + 2} constWeight ^ r` of constant-weight edges. -/
@[expose] def constClosure (A : GeneralNoncommABP R X) :
    Matrix (Fin (A.inner + 2)) (Fin (A.inner + 2)) R :=
  ∑ r ∈ Finset.range (A.inner + 2), A.constWeight ^ r

/-- Embedding of internal vertex `i : Fin A.inner` into `Fin (A.inner + 2)` at index `i + 1`. -/
@[expose] def midIdx (A : GeneralNoncommABP R X) (i : Fin A.inner) : Fin (A.inner + 2) :=
  ⟨i.val + 1, by omega⟩

/-- The underlying index of `A.midIdx i` is `i.val + 1`. -/
theorem midIdx_val (A : GeneralNoncommABP R X) (i : Fin A.inner) :
    (A.midIdx i).val = i.val + 1 := rfl

private theorem strictUpperTri_pow_eq_zero_of_lt {S : Type*} [Semiring S] {N : ℕ}
    {E : Matrix (Fin N) (Fin N) S} (hE : ∀ i j : Fin N, j ≤ i → E i j = 0) :
    ∀ (r : ℕ) (i j : Fin N), j.val < i.val + r → (E ^ r) i j = 0
  | 0, i, j, hij => by
    simp [Matrix.one_apply_ne (show i ≠ j from fun h => by subst h; omega)]
  | r + 1, i, j, hij => by
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : k ≤ i
    · rw [hE i k hik, zero_mul]
    · rw [strictUpperTri_pow_eq_zero_of_lt hE r k j (by omega), mul_zero]

private theorem strictUpperTri_pow_eq_zero {S : Type*} [Semiring S] {N : ℕ}
    {E : Matrix (Fin N) (Fin N) S} (hE : ∀ i j : Fin N, j ≤ i → E i j = 0) :
    E ^ N = 0 :=
  Matrix.ext fun i j => strictUpperTri_pow_eq_zero_of_lt hE N i j (by omega)

private theorem strictUpperTri_geomSum_fix_left {S : Type*} [Semiring S] {N : ℕ}
    {E : Matrix (Fin N) (Fin N) S} (hE : ∀ i j : Fin N, j ≤ i → E i j = 0) :
    (1 : Matrix (Fin N) (Fin N) S) + E * (∑ r ∈ Finset.range N, E ^ r) =
      ∑ r ∈ Finset.range N, E ^ r := by
  rw [Matrix.mul_sum]
  simp_rw [← pow_succ']
  rw [add_comm, ← pow_zero E, ← Finset.sum_range_succ', Finset.sum_range_succ,
    strictUpperTri_pow_eq_zero hE, add_zero]

private theorem strictUpperTri_eq_geomSum_mul_of_fix {S : Type*} [Semiring S] {N : ℕ}
    {E B T : Matrix (Fin N) (Fin N) S} (hE : ∀ i j : Fin N, j ≤ i → E i j = 0)
    (hfix : B + E * T = T) :
    T = (∑ r ∈ Finset.range N, E ^ r) * B := by
  suffices ∀ k, T = (∑ r ∈ Finset.range k, E ^ r) * B + E ^ k * T by
    simpa [strictUpperTri_pow_eq_zero hE] using this N
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Matrix.add_mul, add_assoc, pow_succ, Matrix.mul_assoc,
      ← Matrix.mul_add, hfix, ← ih]

private theorem edgeMatrix_eq_zero_of_le [Fintype X] (A : GeneralNoncommABP R X)
    (i j : Fin (A.inner + 2)) (hji : j ≤ i) :
    A.edgeMatrix i j = 0 := by
  simp [edgeMatrix, edge, A.constWeight_eq_zero i j hji, A.varWeight_eq_zero _ i j hji]

/-- Uniqueness of the path-sum fixed point: any matrix `S` solving `1 + A.edgeMatrix * S = S`
equals `A.pathSum`. -/
theorem eq_pathSum_of_eq_one_add_mul [Fintype X] (A : GeneralNoncommABP R X)
    {S : Matrix (Fin (A.inner + 2)) (Fin (A.inner + 2)) (FreeAlgebra R X)}
    (hfix : 1 + A.edgeMatrix * S = S) :
    S = A.pathSum := by
  simpa only [pathSum, Matrix.mul_one] using
    strictUpperTri_eq_geomSum_mul_of_fix (edgeMatrix_eq_zero_of_le A) hfix

private theorem one_add_edgeMatrix_mul_pathSum [Fintype X] (A : GeneralNoncommABP R X) :
    1 + A.edgeMatrix * A.pathSum = A.pathSum :=
  strictUpperTri_geomSum_fix_left (edgeMatrix_eq_zero_of_le A)

private theorem strictUpperTri_geomSum_eq_zero_of_lt {S : Type*} [Semiring S] {N : ℕ}
    {E : Matrix (Fin N) (Fin N) S} (hE : ∀ i j : Fin N, j ≤ i → E i j = 0)
    {i j : Fin N} (hji : j < i) :
    (∑ r ∈ Finset.range N, E ^ r) i j = 0 := by
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun r _ => strictUpperTri_pow_eq_zero_of_lt hE r i j (by omega)

private theorem strictUpperTri_geomSum_diag {S : Type*} [Semiring S] {N : ℕ}
    {E : Matrix (Fin N) (Fin N) S} (hE : ∀ i j : Fin N, j ≤ i → E i j = 0) (i : Fin N) :
    (∑ r ∈ Finset.range N, E ^ r) i i = 1 := by
  rw [Matrix.sum_apply, Finset.sum_eq_single 0]
  · simp
  · exact fun r _ hr => strictUpperTri_pow_eq_zero_of_lt hE r i i (by omega)
  · exact fun h => absurd (Finset.mem_range.mpr (Nat.zero_lt_of_lt i.isLt)) h

private theorem pathSum_apply_last_of_ne [Fintype X] (A : GeneralNoncommABP R X)
    {i : Fin (A.inner + 2)} (hi : i ≠ Fin.last (A.inner + 1)) :
    A.pathSum i (Fin.last (A.inner + 1)) =
      ∑ k : Fin (A.inner + 2), A.edge i k * A.pathSum k (Fin.last (A.inner + 1)) := by
  have h := congrFun (congrFun (one_add_edgeMatrix_mul_pathSum A) i) (Fin.last (A.inner + 1))
  rw [Matrix.add_apply, Matrix.one_apply_ne hi, zero_add, Matrix.mul_apply] at h
  exact h.symm

private theorem eq_pathSum_last_of_fix [Fintype X] (A : GeneralNoncommABP R X)
    {s : Fin (A.inner + 2) → FreeAlgebra R X}
    (hlast : s (Fin.last (A.inner + 1)) = 1)
    (hstep : ∀ i : Fin (A.inner + 2), i ≠ Fin.last (A.inner + 1) →
      s i = ∑ k : Fin (A.inner + 2), A.edge i k * s k) :
    ∀ i : Fin (A.inner + 2), s i = A.pathSum i (Fin.last (A.inner + 1)) := by
  suffices ∀ d (i : Fin (A.inner + 2)), A.inner + 1 - i.val = d →
      s i = A.pathSum i (Fin.last (A.inner + 1)) from fun i => this _ i rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i hd
    by_cases hi : i = Fin.last (A.inner + 1)
    · rw [hi, hlast, pathSum, strictUpperTri_geomSum_diag (edgeMatrix_eq_zero_of_le A)]
    · rw [hstep i hi, pathSum_apply_last_of_ne A hi]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hik : k ≤ i
      · rw [show A.edge i k = 0 from edgeMatrix_eq_zero_of_le A i k hik, zero_mul, zero_mul]
      · rw [ih (A.inner + 1 - k.val) (by omega) k rfl]

/-- Two-vertex general ABP computing the constant polynomial `c`. -/
@[expose] def ofConst (c : R) : GeneralNoncommABP R X where
  inner := 0
  constWeight := Matrix.of fun i j => if i = 0 ∧ j = 1 then c else 0
  varWeight _ := 0
  constWeight_eq_zero i j hji := by fin_cases i <;> fin_cases j <;> simp_all
  varWeight_eq_zero _ _ _ _ := rfl

private theorem polynomial_of_inner_zero [Fintype X] (A : GeneralNoncommABP R X)
    (h0 : A.inner = 0) : A.polynomial = A.edge 0 (Fin.last (A.inner + 1)) := by
  rw [polynomial, pathSum_apply_last_of_ne A (Fin.ne_of_lt Fin.last_pos),
    Finset.sum_eq_single (Fin.last (A.inner + 1))]
  · rw [pathSum, strictUpperTri_geomSum_diag (edgeMatrix_eq_zero_of_le A), mul_one]
  · intro k _ hk
    have hk0 : k = 0 := Fin.ext (by
      have := k.isLt
      have : k.val ≠ A.inner + 1 := fun h => hk (Fin.ext (by simpa using h))
      change k.val = 0
      omega)
    rw [hk0, show A.edge 0 0 = 0 from edgeMatrix_eq_zero_of_le A 0 0 le_rfl, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- `ofConst c` computes the constant polynomial `algebraMap R (FreeAlgebra R X) c`. -/
theorem polynomial_ofConst [Fintype X] (c : R) :
    (ofConst (X := X) c).polynomial = algebraMap R (FreeAlgebra R X) c := by
  rw [polynomial_of_inner_zero _ rfl]
  change algebraMap R (FreeAlgebra R X) (if (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 then c else 0) +
    ∑ x : X, (0 : R) • ι R x = _
  simp

/-- Two-vertex general ABP computing the variable `x`. -/
@[expose] def ofVar [DecidableEq X] (x : X) : GeneralNoncommABP R X where
  inner := 0
  constWeight := 0
  varWeight y := Matrix.of fun i j => if y = x ∧ i = 0 ∧ j = 1 then 1 else 0
  constWeight_eq_zero _ _ _ := rfl
  varWeight_eq_zero _ i j hji := by fin_cases i <;> fin_cases j <;> simp_all

/-- `ofVar x` computes the degree-1 indeterminate `ι R x`. -/
theorem polynomial_ofVar [Fintype X] [DecidableEq X] (x : X) :
    (ofVar (R := R) x).polynomial = ι R x := by
  rw [polynomial_of_inner_zero _ rfl]
  change algebraMap R (FreeAlgebra R X) 0 +
    ∑ y : X, (if y = x ∧ (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 then (1 : R) else 0) • ι R y = _
  simp

/-- Scale a `GeneralNoncommABP` by a scalar `c` on outgoing edges from source `0`. -/
@[expose] def smul (A : GeneralNoncommABP R X) (c : R) : GeneralNoncommABP R X where
  inner := A.inner
  constWeight := Matrix.of fun i j => if i = 0 then c * A.constWeight i j else A.constWeight i j
  varWeight x := Matrix.of fun i j => if i = 0 then c * A.varWeight x i j else A.varWeight x i j
  constWeight_eq_zero i j hji := by simp [A.constWeight_eq_zero i j hji]
  varWeight_eq_zero x i j hji := by simp [A.varWeight_eq_zero x i j hji]

/-- Scaling outgoing edges from source `0` scales the computed polynomial by `c`. -/
theorem polynomial_smul [Fintype X] (A : GeneralNoncommABP R X) (c : R) :
    (A.smul c).polynomial = c • A.polynomial := by
  let s : Fin (A.inner + 2) → FreeAlgebra R X :=
    fun i => (if i = 0 then c else 1) • A.pathSum i (Fin.last (A.inner + 1))
  have hlast : s (Fin.last (A.inner + 1)) = 1 := by
    simp only [s, Fin.ne_of_gt Fin.last_pos, ↓reduceIte, one_smul, pathSum]
    exact strictUpperTri_geomSum_diag (edgeMatrix_eq_zero_of_le A) _
  have hstep : ∀ i : Fin (A.inner + 2), i ≠ Fin.last (A.inner + 1) →
      s i = ∑ k : Fin (A.inner + 2), (A.smul c).edge i k * s k := fun i hi => by
    dsimp only [s]
    rw [pathSum_apply_last_of_ne A hi, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hedge : (A.smul c).edge i k = (if i = 0 then c else 1) • A.edge i k := by
      change algebraMap R (FreeAlgebra R X)
          (if i = 0 then c * A.constWeight i k else A.constWeight i k) +
        ∑ x : X, (if i = 0 then c * A.varWeight x i k else A.varWeight x i k) • ι R x = _
      split_ifs
      · simp only [edge, Algebra.smul_def, map_mul, mul_add, Finset.mul_sum, mul_assoc]
      · simp only [one_smul]
        rfl
    rw [hedge, smul_mul_assoc]
    by_cases hk0 : k = 0
    · subst hk0
      rw [show A.edge i 0 = 0 from edgeMatrix_eq_zero_of_le A i 0 (Fin.zero_le i),
        zero_mul, zero_mul, smul_zero]
    · rw [ite_eq_right hk0, one_smul]
  exact (eq_pathSum_last_of_fix (A.smul c) hlast hstep (0 : Fin (A.inner + 2))).symm.trans (by
    change (if (0 : Fin (A.inner + 2)) = 0 then c else 1) • A.pathSum 0 (Fin.last (A.inner + 1)) = _
    rw [ite_eq_left rfl]
    rfl)

private theorem sum_fin_inner_split {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : Fin (n + 2) → M) :
    ∑ k : Fin (n + 2), f k =
      f 0 + (∑ k : Fin n, f ⟨k.val + 1, by omega⟩) + f (Fin.last (n + 1)) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Fin.castSucc_zero, add_assoc]
  rfl

private theorem pathSum_last_split [Fintype X] (A : GeneralNoncommABP R X)
    {u : Fin (A.inner + 2)} (hu : u ≠ Fin.last (A.inner + 1)) :
    A.pathSum u (Fin.last (A.inner + 1)) =
      (∑ k : Fin A.inner,
        A.edge u ⟨k.val + 1, by omega⟩ * A.pathSum ⟨k.val + 1, by omega⟩ (Fin.last (A.inner + 1))) +
        A.edge u (Fin.last (A.inner + 1)) := by
  rw [pathSum_apply_last_of_ne A hu, sum_fin_inner_split A.inner,
    show A.edge u 0 = 0 from edgeMatrix_eq_zero_of_le A u 0 (Fin.zero_le u), zero_mul, zero_add,
    pathSum, strictUpperTri_geomSum_diag (edgeMatrix_eq_zero_of_le A), mul_one]

/-- Piecewise entry formula for the direct-sum matrix embedding of two strictly upper-triangular
matrices of dimensions `(n1 + 2)` and `(n2 + 2)`. -/
@[expose] def addEntry {S : Type*} [AddZeroClass S] {n1 n2 : ℕ}
    (W₁ : Matrix (Fin (n1 + 2)) (Fin (n1 + 2)) S)
    (W₂ : Matrix (Fin (n2 + 2)) (Fin (n2 + 2)) S)
    (i j : Fin (n1 + n2 + 2)) : S :=
  if i.val < j.val then
    if i.val = 0 then
      if hj1 : j.val ≤ n1 then W₁ 0 ⟨j.val, by omega⟩
      else if hj2 : j.val ≤ n1 + n2 then W₂ 0 ⟨j.val - n1, by omega⟩
      else W₁ 0 (Fin.last (n1 + 1)) + W₂ 0 (Fin.last (n2 + 1))
    else if hi1 : i.val ≤ n1 then
      if hj1 : j.val ≤ n1 then W₁ ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
      else if j.val ≤ n1 + n2 then 0
      else W₁ ⟨i.val, by omega⟩ (Fin.last (n1 + 1))
    else if hi2 : i.val ≤ n1 + n2 then
      if j.val ≤ n1 then 0
      else if hj2 : j.val ≤ n1 + n2 then
        W₂ ⟨i.val - n1, by omega⟩ ⟨j.val - n1, by omega⟩
      else W₂ ⟨i.val - n1, by omega⟩ (Fin.last (n2 + 1))
    else 0
  else 0

/-- Direct-sum addition `A + B` of two `GeneralNoncommABP`s sharing the same source and sink. -/
def add (A B : GeneralNoncommABP R X) : GeneralNoncommABP R X where
  inner := A.inner + B.inner
  constWeight := Matrix.of (addEntry A.constWeight B.constWeight)
  varWeight x := Matrix.of (addEntry (A.varWeight x) (B.varWeight x))
  constWeight_eq_zero i j hji := by simp [addEntry, Nat.not_lt.mpr hji]
  varWeight_eq_zero x i j hji := by simp [addEntry, Nat.not_lt.mpr hji]

/-- The direct sum `A.add B` has `A.inner + B.inner` internal vertices. -/
theorem add_inner (A B : GeneralNoncommABP R X) : (A.add B).inner = A.inner + B.inner := by
  rfl

/-- Entrywise characterization of `(A.add B).constWeight`. -/
theorem add_constWeight_apply (A B : GeneralNoncommABP R X)
    (i j : Fin (A.inner + B.inner + 2)) :
    (A.add B).constWeight ⟨i.val, (A.add_inner B).symm ▸ i.isLt⟩
        ⟨j.val, (A.add_inner B).symm ▸ j.isLt⟩ =
      addEntry A.constWeight B.constWeight i j := by
  rfl

/-- Entrywise characterization of `(A.add B).varWeight x`. -/
theorem add_varWeight_apply (A B : GeneralNoncommABP R X) (x : X)
    (i j : Fin (A.inner + B.inner + 2)) :
    (A.add B).varWeight x ⟨i.val, (A.add_inner B).symm ▸ i.isLt⟩
        ⟨j.val, (A.add_inner B).symm ▸ j.isLt⟩ =
      addEntry (A.varWeight x) (B.varWeight x) i j := by
  rfl

/-- Direct-sum addition computes the sum of polynomials:
`(A.add B).polynomial = A.polynomial + B.polynomial`. -/
theorem polynomial_add [Fintype X] (A B : GeneralNoncommABP R X) :
    (A.add B).polynomial = A.polynomial + B.polynomial := by
  have hedge : ∀ i j : Fin (A.inner + B.inner + 2),
      (A.add B).edge i j = addEntry A.edgeMatrix B.edgeMatrix i j := fun i j => by
    dsimp only [edge, add, addEntry, edgeMatrix, Matrix.of_apply]
    split_ifs <;> simp only [map_zero, zero_smul, Finset.sum_const_zero, add_zero,
      map_add, add_smul, Finset.sum_add_distrib]
    ac_rfl
  have hE : ∀ (C : GeneralNoncommABP R X) u v, C.edgeMatrix u v = C.edge u v := fun _ _ _ => rfl
  have h0 : ∀ (C : GeneralNoncommABP R X) u v, v.val ≤ u.val → C.edge u v = 0 :=
    edgeMatrix_eq_zero_of_le
  have hA : ∀ (i : Fin (A.inner + B.inner + 2)) (_ : i.val ≤ A.inner) (k : Fin A.inner),
      addEntry A.edgeMatrix B.edgeMatrix i ⟨k.val + 1, by omega⟩ =
        A.edge ⟨i.val, by omega⟩ ⟨k.val + 1, by omega⟩ := fun _ _ _ => by grind [addEntry]
  have hB : ∀ (i : Fin (A.inner + B.inner + 2))
      (_ : i.val = 0 ∨ (A.inner < i.val ∧ i.val ≤ A.inner + B.inner)) (k : Fin B.inner),
      addEntry A.edgeMatrix B.edgeMatrix i ⟨A.inner + k.val + 1, by omega⟩ =
        B.edge ⟨i.val - A.inner, by omega⟩ ⟨k.val + 1, by omega⟩ := fun _ _ _ => by grind [addEntry]
  let s : Fin (A.inner + B.inner + 2) → FreeAlgebra R X := fun i =>
    if i.val = 0 then A.polynomial + B.polynomial
    else if hi1 : i.val ≤ A.inner then A.pathSum ⟨i.val, by omega⟩ (Fin.last (A.inner + 1))
    else if hi2 : i.val ≤ A.inner + B.inner then
      B.pathSum ⟨i.val - A.inner, by omega⟩ (Fin.last (B.inner + 1))
    else 1
  have hlast : s (Fin.last (A.inner + B.inner + 1)) = 1 := by grind
  have hstep : ∀ i : Fin (A.inner + B.inner + 2), i ≠ Fin.last (A.inner + B.inner + 1) →
      s i = ∑ k : Fin (A.inner + B.inner + 2), (A.add B).edge i k * s k := fun i hi => by
    suffices s i = ∑ k : Fin (A.inner + B.inner + 2), addEntry A.edgeMatrix B.edgeMatrix i k * s k
      from this.trans (Finset.sum_congr rfl fun k _ => congrArg (· * s k) (hedge i k).symm)
    rw [sum_fin_inner_split (A.inner + B.inner), Fin.sum_univ_add, hlast, mul_one]
    simp only [Fin.val_castAdd, Fin.val_natAdd,
      show addEntry A.edgeMatrix B.edgeMatrix i 0 = 0 by grind [addEntry], zero_mul, zero_add,
      show ∀ k : Fin A.inner, s ⟨k.val + 1, by omega⟩ =
        A.pathSum ⟨k.val + 1, by omega⟩ (Fin.last (A.inner + 1)) from fun _ => by grind,
      show ∀ k : Fin B.inner, s ⟨A.inner + k.val + 1, by omega⟩ =
        B.pathSum ⟨k.val + 1, by omega⟩ (Fin.last (B.inner + 1)) from fun _ => by grind]
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [show s 0 = A.polynomial + B.polynomial by grind, polynomial, polynomial,
        pathSum_last_split A (Fin.ne_of_lt Fin.last_pos),
        pathSum_last_split B (Fin.ne_of_lt Fin.last_pos),
        show addEntry A.edgeMatrix B.edgeMatrix 0 (Fin.last (A.inner + B.inner + 1)) =
          A.edge 0 (Fin.last (A.inner + 1)) + B.edge 0 (Fin.last (B.inner + 1)) by grind [addEntry]]
      simp only [hA 0 (Nat.zero_le _), hB 0 (Or.inl rfl), Fin.val_zero, Nat.zero_sub, Fin.mk_zero]
      abel
    · by_cases hi1 : i.val ≤ A.inner
      · rw [show s i = A.pathSum ⟨i.val, by omega⟩ (Fin.last (A.inner + 1)) by grind,
          pathSum_last_split A (Fin.ne_of_lt (Fin.mk_lt_mk.mpr (by omega))),
          show addEntry A.edgeMatrix B.edgeMatrix i (Fin.last (A.inner + B.inner + 1)) =
            A.edge ⟨i.val, by omega⟩ (Fin.last (A.inner + 1)) by grind [addEntry]]
        simp_rw [hA i hi1, show ∀ k : Fin B.inner, addEntry A.edgeMatrix B.edgeMatrix i
          ⟨A.inner + k.val + 1, by omega⟩ = 0 from fun _ => by grind [addEntry],
          zero_mul, Finset.sum_const_zero, add_zero]
      · rw [show s i = B.pathSum ⟨i.val - A.inner, by omega⟩ (Fin.last (B.inner + 1)) by grind,
          pathSum_last_split B (Fin.ne_of_lt (Fin.mk_lt_mk.mpr (by grind))),
          show addEntry A.edgeMatrix B.edgeMatrix i (Fin.last (A.inner + B.inner + 1)) =
            B.edge ⟨i.val - A.inner, by omega⟩ (Fin.last (B.inner + 1)) by grind [addEntry]]
        simp_rw [hB i (Or.inr ⟨by omega, by grind⟩), show ∀ k : Fin A.inner, addEntry A.edgeMatrix
          B.edgeMatrix i ⟨k.val + 1, by omega⟩ = 0 from fun _ => by grind [addEntry],
          zero_mul, Finset.sum_const_zero, zero_add]
  exact (eq_pathSum_last_of_fix (A.add B) hlast hstep
    (0 : Fin (A.inner + B.inner + 2))).symm.trans (by grind)

/-- Piecewise entry formula for series-composition matrix embedding of two strictly
upper-triangular matrices of dimensions `(n1 + 2)` and `(n2 + 2)`. -/
@[expose] def mulEntry {S : Type*} [Zero S] {n1 n2 : ℕ}
    (W₁ : Matrix (Fin (n1 + 2)) (Fin (n1 + 2)) S)
    (W₂ : Matrix (Fin (n2 + 2)) (Fin (n2 + 2)) S)
    (i j : Fin (n1 + n2 + 1 + 2)) : S :=
  if i.val < j.val then
    if hi : i.val ≤ n1 + 1 then
      if hj : j.val ≤ n1 + 1 then W₁ ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
      else if i.val = n1 + 1 then W₂ 0 ⟨j.val - (n1 + 1), by omega⟩
      else 0
    else W₂ ⟨i.val - (n1 + 1), by omega⟩ ⟨j.val - (n1 + 1), by omega⟩
  else 0

/-- Series composition `A * B` of two `GeneralNoncommABP`s, identifying `A`'s sink with `B`'s
source at internal vertex `A.inner + 1`. -/
def mul (A B : GeneralNoncommABP R X) : GeneralNoncommABP R X where
  inner := A.inner + B.inner + 1
  constWeight := Matrix.of (mulEntry A.constWeight B.constWeight)
  varWeight x := Matrix.of (mulEntry (A.varWeight x) (B.varWeight x))
  constWeight_eq_zero i j hji := by simp [mulEntry, Nat.not_lt.mpr hji]
  varWeight_eq_zero x i j hji := by simp [mulEntry, Nat.not_lt.mpr hji]

/-- The series composition `A.mul B` has `A.inner + B.inner + 1` internal vertices. -/
theorem mul_inner (A B : GeneralNoncommABP R X) : (A.mul B).inner = A.inner + B.inner + 1 := by
  rfl

/-- Entrywise characterization of `(A.mul B).constWeight`. -/
theorem mul_constWeight_apply (A B : GeneralNoncommABP R X)
    (i j : Fin (A.inner + B.inner + 1 + 2)) :
    (A.mul B).constWeight ⟨i.val, (A.mul_inner B).symm ▸ i.isLt⟩
        ⟨j.val, (A.mul_inner B).symm ▸ j.isLt⟩ =
      mulEntry A.constWeight B.constWeight i j := by
  rfl

/-- Entrywise characterization of `(A.mul B).varWeight x`. -/
theorem mul_varWeight_apply (A B : GeneralNoncommABP R X) (x : X)
    (i j : Fin (A.inner + B.inner + 1 + 2)) :
    (A.mul B).varWeight x ⟨i.val, (A.mul_inner B).symm ▸ i.isLt⟩
        ⟨j.val, (A.mul_inner B).symm ▸ j.isLt⟩ =
      mulEntry (A.varWeight x) (B.varWeight x) i j := by
  rfl

/-- Series composition computes the non-commutative product of polynomials:
`(A.mul B).polynomial = A.polynomial * B.polynomial`. -/
theorem polynomial_mul [Fintype X] (A B : GeneralNoncommABP R X) :
    (A.mul B).polynomial = A.polynomial * B.polynomial := by
  have hedge : ∀ i j : Fin (A.inner + B.inner + 1 + 2),
      (A.mul B).edge i j = mulEntry A.edgeMatrix B.edgeMatrix i j := fun i j => by
    dsimp only [edge, mul, mulEntry, edgeMatrix, Matrix.of_apply]
    split_ifs <;> first | rfl | simp
  have hE : ∀ (C : GeneralNoncommABP R X) u v, C.edgeMatrix u v = C.edge u v := fun _ _ _ => rfl
  have h0 : ∀ (C : GeneralNoncommABP R X) u v, v.val ≤ u.val → C.edge u v = 0 :=
    fun C u v h => edgeMatrix_eq_zero_of_le C u v h
  let s : Fin (A.inner + B.inner + 1 + 2) → FreeAlgebra R X := fun i =>
    if hi : i.val ≤ A.inner then
      A.pathSum ⟨i.val, by omega⟩ (Fin.last (A.inner + 1)) * B.polynomial
    else B.pathSum ⟨i.val - (A.inner + 1), by omega⟩ (Fin.last (B.inner + 1))
  have hlast : s (Fin.last (A.inner + B.inner + 1 + 1)) = 1 := by
    rw [show s (Fin.last (A.inner + B.inner + 1 + 1)) =
        B.pathSum (Fin.last (B.inner + 1)) (Fin.last (B.inner + 1)) by grind,
      pathSum, strictUpperTri_geomSum_diag (edgeMatrix_eq_zero_of_le B)]
  have hstep : ∀ i : Fin (A.inner + B.inner + 1 + 2), i ≠ Fin.last (A.inner + B.inner + 1 + 1) →
      s i = ∑ k : Fin (A.inner + B.inner + 1 + 2), (A.mul B).edge i k * s k := fun i hi => by
    suffices s i = ∑ k : Fin (A.inner + B.inner + 1 + 2),
        mulEntry A.edgeMatrix B.edgeMatrix i k * s k
      from this.trans (Finset.sum_congr rfl fun k _ => congrArg (· * s k) (hedge i k).symm)
    rw [← (Fin.castOrderIso (by omega : (A.inner + 2) + (B.inner + 1) =
        A.inner + B.inner + 1 + 2)).toEquiv.sum_comp, Fin.sum_univ_add]
    simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply]
    by_cases hi1 : i.val ≤ A.inner
    · rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun k : Fin (B.inner + 1) => _) fun k _ => by
          rw [show mulEntry A.edgeMatrix B.edgeMatrix i _ = 0 by
            grind [mulEntry, Fin.val_cast, Fin.val_natAdd], zero_mul],
        add_zero,
        show s i = A.pathSum ⟨i.val, by omega⟩ (Fin.last (A.inner + 1)) * B.polynomial by grind,
        pathSum_apply_last_of_ne A (Fin.ne_of_lt (Fin.mk_lt_mk.mpr (by omega))), Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show s _ = A.pathSum k (Fin.last (A.inner + 1)) * B.polynomial by
            by_cases hk : k.val ≤ A.inner
            · grind [Fin.val_cast, Fin.val_castAdd]
            · obtain rfl : k = Fin.last (A.inner + 1) := by grind
              rw [show s _ = B.polynomial by grind [polynomial, Fin.val_cast, Fin.val_castAdd],
                pathSum, strictUpperTri_geomSum_diag (edgeMatrix_eq_zero_of_le A), one_mul],
        ← mul_assoc]
      congr 2
      grind [mulEntry, Fin.val_cast, Fin.val_castAdd]
    · have hilt : i.val < A.inner + B.inner + 1 + 1 := by grind
      rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun k : Fin (A.inner + 2) => _) fun k _ => by
          rw [show mulEntry A.edgeMatrix B.edgeMatrix i _ = 0 by
            grind [mulEntry, Fin.val_cast, Fin.val_castAdd], zero_mul],
        zero_add,
        show s i = B.pathSum ⟨i.val - (A.inner + 1), by omega⟩ (Fin.last (B.inner + 1)) by grind,
        pathSum_apply_last_of_ne B (Fin.ne_of_lt (Fin.mk_lt_mk.mpr (by omega))), Fin.sum_univ_succ,
        show B.edge ⟨i.val - (A.inner + 1), by omega⟩ 0 = 0 from
          edgeMatrix_eq_zero_of_le B _ 0 (Fin.zero_le _), zero_mul, zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show s _ = B.pathSum k.succ (Fin.last (B.inner + 1)) by
        grind [Fin.val_cast, Fin.val_natAdd]]
      congr 1
      grind [mulEntry, Fin.val_cast, Fin.val_natAdd]
  exact (eq_pathSum_last_of_fix (A.mul B) hlast hstep
    (0 : Fin (A.inner + B.inner + 1 + 2))).symm.trans (by grind [polynomial])

/-- Homogenized layered `NoncommABP R X d` extracting the degree-`d` homogeneous component of a
`GeneralNoncommABP R X` for `d ≥ 1`. -/
@[expose] def toNoncommABP (A : GeneralNoncommABP R X) :
    (d : ℕ) → 1 ≤ d → NoncommABP R X d
  | 0, hd => absurd hd (by omega)
  | 1, _ =>
    { width := fun _ => 1
      width_zero := rfl
      width_deg := rfl
      weight := fun _ x _ _ =>
        (A.constClosure * A.varWeight x * A.constClosure) 0 (Fin.last (A.inner + 1)) }
  | m + 2, _ =>
    { width := fun k => if k = 0 ∨ k = m + 2 then 1 else A.inner
      width_zero := by simp
      width_deg := by simp
      weight := fun k x =>
        if hk0 : k = 0 then
          Matrix.of fun _ j =>
            (A.constClosure * A.varWeight x) 0 (A.midIdx (Fin.cast (by simp [hk0]) j))
        else if hklast : k = m + 1 then
          Matrix.of fun i _ =>
            (A.constClosure * A.varWeight x * A.constClosure)
              (A.midIdx (Fin.cast (by simp [hklast]) i)) (Fin.last (A.inner + 1))
        else if hklt : k < m + 1 then
          Matrix.of fun i j =>
            (A.constClosure * A.varWeight x)
              (A.midIdx (Fin.cast (ite_eq_right_iff.mpr (fun h => absurd h (by omega))) i))
              (A.midIdx (Fin.cast (ite_eq_right_iff.mpr (fun h => absurd h (by omega))) j))
        else 0 }

private def stepProd (A : GeneralNoncommABP R X) :
    List X → Matrix (Fin (A.inner + 2)) (Fin (A.inner + 2)) R
  | [] => 1
  | x :: xs => A.constClosure * A.varWeight x * stepProd A xs

private theorem stepProd_append (A : GeneralNoncommABP R X) (xs ys : List X) :
    stepProd A (xs ++ ys) = stepProd A xs * stepProd A ys := by
  induction xs with
  | nil => simp [stepProd]
  | cons x xs ih => simp [stepProd, ih, Matrix.mul_assoc]

private theorem freeMonoid_ne_of_length_ne {u v : FreeMonoid X}
    (h : u.toList.length ≠ v.toList.length) : u ≠ v :=
  fun heq => h (congrArg (fun w : FreeMonoid X => w.toList.length) heq)

/-- Constant-word coefficient of a left multiplication by an edge affine form. -/
theorem coeff_one_edge_mul [Fintype X] (A : GeneralNoncommABP R X)
    (i k : Fin (A.inner + 2)) (q : FreeAlgebra R X) :
    coeff (1 : FreeMonoid X) (A.edge i k * q) =
      A.constWeight i k * coeff (1 : FreeMonoid X) q := by
  rw [edge, add_mul, ← Algebra.smul_def, Finset.sum_mul, map_add, map_smul, smul_eq_mul, map_sum,
    Finset.sum_eq_zero fun x _ => ?_, add_zero]
  rw [smul_mul_assoc, map_smul, coeff_mul, FreeMonoid.toList_one, List.length_nil]
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, List.take_nil, List.drop_nil]
  change A.varWeight x i k • (coeff (1 : FreeMonoid X) (ι R x) * coeff (1 : FreeMonoid X) q) = 0
  rw [coeff_ι, Finsupp.single_eq_of_ne (freeMonoid_ne_of_length_ne (by simp)), zero_mul, smul_zero]

/-- Nonempty-word coefficient of a left multiplication by an edge affine form. -/
theorem coeff_of_mul_edge_mul [Fintype X] (A : GeneralNoncommABP R X)
    (i k : Fin (A.inner + 2)) (q : FreeAlgebra R X) (x : X) (w : FreeMonoid X) :
    coeff (FreeMonoid.of x * w) (A.edge i k * q) =
      A.constWeight i k * coeff (FreeMonoid.of x * w) q + A.varWeight x i k * coeff w q := by
  rw [edge, add_mul, ← Algebra.smul_def, Finset.sum_mul, map_add, map_smul, smul_eq_mul, map_sum]
  congr 1
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
  · rw [smul_mul_assoc, map_smul, coeff_mul_mul_of_isHomogeneous q _ _ (isHomogeneous_ι x),
      coeff_ι, Finsupp.single_eq_same, one_mul, smul_eq_mul]
  · intro y _ hy
    rw [smul_mul_assoc, map_smul, coeff_mul_mul_of_isHomogeneous q _ _ (isHomogeneous_ι y),
      coeff_ι, Finsupp.single_eq_of_ne (FreeMonoid.of_injective.ne hy.symm), zero_mul, smul_zero]

private theorem coeff_pathSum_eq_stepProd [Fintype X] (A : GeneralNoncommABP R X) (xs : List X) :
    Matrix.of (fun i j => coeff (FreeMonoid.ofList xs) (A.pathSum i j)) =
      stepProd A xs * A.constClosure := by
  induction xs with
  | nil =>
    rw [stepProd, Matrix.one_mul]
    refine (strictUpperTri_eq_geomSum_mul_of_fix A.constWeight_eq_zero ?_).trans (Matrix.mul_one _)
    ext i j
    have hc := congrArg (coeff (1 : FreeMonoid X))
      (congrFun (congrFun (one_add_edgeMatrix_mul_pathSum A) i) j)
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, map_add, map_sum,
      edgeMatrix, coeff_one_edge_mul] at hc ⊢
    change (1 : Matrix (Fin (A.inner + 2)) (Fin (A.inner + 2)) R) i j +
        ∑ k, A.constWeight i k * coeff (1 : FreeMonoid X) (A.pathSum k j) =
      coeff (1 : FreeMonoid X) (A.pathSum i j)
    rw [← hc]
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply, coeff_one]
  | cons x xs ih =>
    let M := Matrix.of (fun i j => coeff (FreeMonoid.ofList (x :: xs)) (A.pathSum i j))
    let M' := Matrix.of (fun i j => coeff (FreeMonoid.ofList xs) (A.pathSum i j))
    have hM : M = A.constClosure * (A.varWeight x * M') :=
      strictUpperTri_eq_geomSum_mul_of_fix A.constWeight_eq_zero (by
        ext i j
        have hc := congrArg (coeff (FreeMonoid.ofList (x :: xs)))
          (congrFun (congrFun (one_add_edgeMatrix_mul_pathSum A) i) j)
        simp only [Matrix.add_apply, Matrix.mul_apply, map_add, map_sum, edgeMatrix,
          Matrix.of_apply, FreeMonoid.ofList_cons, coeff_of_mul_edge_mul] at hc
        have h10 : coeff (FreeMonoid.of x * FreeMonoid.ofList xs)
            ((1 : Matrix (Fin (A.inner + 2)) (Fin (A.inner + 2)) (FreeAlgebra R X)) i j) = 0 := by
          by_cases hij : i = j
          · rw [hij, Matrix.one_apply_eq, coeff_one,
              Finsupp.single_eq_of_ne (freeMonoid_ne_of_length_ne (by simp))]
          · rw [Matrix.one_apply_ne hij, map_zero]
        rw [h10, zero_add] at hc
        rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, add_comm,
          ← Finset.sum_add_distrib]
        exact hc)
    exact hM.trans (by dsimp only [M']; rw [ih, stepProd, Matrix.mul_assoc, Matrix.mul_assoc])

private theorem constClosure_mul_varWeight_eq_zero_of_le (A : GeneralNoncommABP R X) (x : X)
    {i j : Fin (A.inner + 2)} (hji : j ≤ i) :
    (A.constClosure * A.varWeight x) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hki : k < i
  · rw [constClosure, strictUpperTri_geomSum_eq_zero_of_lt A.constWeight_eq_zero hki, zero_mul]
  · rw [A.varWeight_eq_zero x k j (le_trans hji (not_lt.mp hki)), mul_zero]

private theorem stepProd_eq_zero_of_lt (A : GeneralNoncommABP R X) :
    ∀ (xs : List X) (i j : Fin (A.inner + 2)), j.val < i.val + xs.length → stepProd A xs i j = 0
  | [], i, j, hij => by
    simp only [List.length_nil, add_zero] at hij
    simp [stepProd, Matrix.one_apply_ne (show i ≠ j from fun h => by subst h; omega)]
  | x :: xs, i, j, hij => by
    rw [stepProd, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : k ≤ i
    · rw [constClosure_mul_varWeight_eq_zero_of_le A x hik, zero_mul]
    · rw [stepProd_eq_zero_of_lt A xs k j (by simp only [List.length_cons] at hij; omega), mul_zero]

private theorem toNoncommABP_width_mid (A : GeneralNoncommABP R X) {m k : ℕ}
    (hd : 1 ≤ m + 2) (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) :
    (A.toNoncommABP (m + 2) hd).width k = A.inner := by
  dsimp only [toNoncommABP]
  simp [show k ≠ 0 by omega, show k ≠ m + 2 by omega]

private theorem stepProd_snoc_mul_apply (A : GeneralNoncommABP R X) {k : ℕ}
    (v : Fin (k + 2) → X) (M : Matrix (Fin (A.inner + 2)) (Fin (A.inner + 2)) R)
    (hlast : ∀ j, (A.constClosure * A.varWeight (v (Fin.last (k + 1))) * M)
      (Fin.last (A.inner + 1)) j = 0)
    (j : Fin (A.inner + 2)) :
    (stepProd A (List.ofFn (Fin.snoc (Fin.init v) (v (Fin.last (k + 1))))) * M) 0 j =
      ∑ i : Fin A.inner,
        stepProd A (List.ofFn (Fin.init v)) 0 (A.midIdx i) *
          (A.constClosure * A.varWeight (v (Fin.last (k + 1))) * M) (A.midIdx i) j := by
  rw [show List.ofFn (Fin.snoc (Fin.init v) (v (Fin.last (k + 1)))) =
      List.ofFn (Fin.init v) ++ [v (Fin.last (k + 1))] by
        rw [List.ofFn_succ', List.concat_eq_append]
        simp [Fin.init],
    stepProd_append, stepProd, stepProd, Matrix.mul_one, Matrix.mul_assoc,
    Matrix.mul_apply, sum_fin_inner_split A.inner,
    stepProd_eq_zero_of_lt A _ 0 0 (by simp), zero_mul, zero_add, hlast j, mul_zero, add_zero]
  rfl

private theorem coeff_pre_toNoncommABP [Fintype X] (A : GeneralNoncommABP R X) {m : ℕ}
    (hd : 1 ≤ m + 2) :
    ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) (v : Fin k → X)
      (j : Fin ((A.toNoncommABP (m + 2) hd).width k)),
      coeff (FreeMonoid.ofFn v) ((A.toNoncommABP (m + 2) hd).pre k j) =
        stepProd A (List.ofFn v) 0
          (A.midIdx (Fin.cast (toNoncommABP_width_mid A hd hk1 hkm) j))
  | 0, hk1, _, _, _ => absurd hk1 (by omega)
  | 1, _, _, v, j => by
    rw [← Fin.snoc_init_self v, FreeMonoid.ofFn_snoc, NoncommABP.coeff_pre_succ,
      sum_fin_of_eq_one (A.toNoncommABP (m + 2) hd).width_zero, FreeMonoid.ofFn_zero,
      NoncommABP.pre_zero, coeff_one, Finsupp.single_eq_same, one_mul,
      show List.ofFn (Fin.snoc (Fin.init v) (v (Fin.last 0))) = [v 0] by
        simp [List.ofFn_succ, Fin.snoc],
      stepProd, stepProd, Matrix.mul_one]
    rfl
  | k' + 2, hk1, hkm, v, j => by
    have hstep := stepProd_snoc_mul_apply A v 1
      (fun l => by
        rw [Matrix.mul_one]
        exact constClosure_mul_varWeight_eq_zero_of_le A _ (Fin.le_last l))
      (A.midIdx (Fin.cast (toNoncommABP_width_mid A hd hk1 hkm) j))
    rw [Matrix.mul_one] at hstep
    rw [← Fin.snoc_init_self v, FreeMonoid.ofFn_snoc, NoncommABP.coeff_pre_succ, hstep]
    refine Fintype.sum_equiv
      (Fin.castOrderIso (toNoncommABP_width_mid A hd (Nat.succ_pos k') (by omega))).toEquiv
      _ _ fun i => ?_
    rw [coeff_pre_toNoncommABP A hd (k' + 1) (Nat.succ_pos k') (by omega) (Fin.init v) i,
      Matrix.mul_one]
    dsimp only [toNoncommABP]
    simp only [Nat.succ_ne_zero k', show k' + 1 ≠ m + 1 by omega, show k' + 1 < m + 1 by omega,
      ↓reduceDIte]
    rfl

/-- Homogenization correctness: for `d ≥ 1`, `A.toNoncommABP d hd` preserves every degree-`d`
monomial coefficient of `A.polynomial`. -/
theorem coeff_polynomial_toNoncommABP [Fintype X] (A : GeneralNoncommABP R X) {d : ℕ}
    (hd : 1 ≤ d) (w : FreeMonoid X) (hw : w.toList.length = d) :
    coeff w (A.toNoncommABP d hd).polynomial = coeff w A.polynomial := by
  obtain ⟨u, rfl⟩ := FreeMonoid.exists_ofFn_eq w hw
  have hA : coeff (FreeMonoid.ofFn u) A.polynomial =
      (stepProd A (List.ofFn u) * A.constClosure) 0 (Fin.last (A.inner + 1)) := by
    simpa [polynomial, FreeMonoid.ofFn] using
      congrFun (congrFun (coeff_pathSum_eq_stepProd A (List.ofFn u)) 0) (Fin.last (A.inner + 1))
  rw [hA]
  match d, hd, u with
  | 0, hd, _ => exact absurd hd (by omega)
  | 1, hd, u =>
    rw [show FreeMonoid.ofFn u = FreeMonoid.ofFn (Fin.init u) * FreeMonoid.of (u 0) by
        rw [← FreeMonoid.ofFn_snoc, show u 0 = u (Fin.last 0) from rfl, Fin.snoc_init_self],
      NoncommABP.polynomial, map_sum,
      sum_fin_of_eq_one (rfl : (A.toNoncommABP 1 hd).width 1 = 1),
      NoncommABP.coeff_pre_succ, sum_fin_of_eq_one (rfl : (A.toNoncommABP 1 hd).width 0 = 1),
      FreeMonoid.ofFn_zero, NoncommABP.pre_zero, coeff_one, Finsupp.single_eq_same, one_mul]
    dsimp only [toNoncommABP]
    simp [List.ofFn_succ, stepProd]
  | m + 2, hd, u =>
    rw [← Fin.snoc_init_self u, NoncommABP.polynomial, map_sum,
      sum_fin_of_eq_one (A.toNoncommABP (m + 2) hd).width_deg,
      stepProd_snoc_mul_apply A u A.constClosure (fun l => by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun k _ => by
          rw [constClosure_mul_varWeight_eq_zero_of_le A _ (Fin.le_last k), zero_mul]),
      FreeMonoid.ofFn_snoc, NoncommABP.coeff_pre_succ]
    refine Fintype.sum_equiv
      (Fin.castOrderIso (toNoncommABP_width_mid A hd (Nat.succ_pos m) le_rfl)).toEquiv
      _ _ fun i => ?_
    rw [coeff_pre_toNoncommABP A hd (m + 1) (Nat.succ_pos m) le_rfl (Fin.init u) i]
    dsimp only [toNoncommABP]
    simp only [Nat.succ_ne_zero m, ↓reduceDIte]
    rfl

private theorem coeff_polynomial_one [Fintype X] (A : GeneralNoncommABP R X) :
    coeff (1 : FreeMonoid X) A.polynomial = A.constClosure 0 (Fin.last (A.inner + 1)) := by
  simpa [polynomial, stepProd] using
    congrFun (congrFun (A.coeff_pathSum_eq_stepProd []) 0) (Fin.last (A.inner + 1))

/-- Degree-by-degree vanishing characterization for a `GeneralNoncommABP`: `A.polynomial = 0` iff
its constant term vanishes and each homogenized layered component of degree `1 ≤ d ≤ A.inner + 1`
vanishes. -/
theorem polynomial_eq_zero_iff {S : Type*} [CommRing S] [Fintype X]
    (A : GeneralNoncommABP S X) :
    A.polynomial = 0 ↔
      A.constClosure 0 (Fin.last (A.inner + 1)) = 0 ∧
        ∀ m < A.inner + 1, (A.toNoncommABP (m + 1) (Nat.succ_pos m)).polynomial = 0 := by
  constructor
  · intro hzero
    refine ⟨by rw [← coeff_polynomial_one, hzero, map_zero], fun m _ =>
      FreeAlgebra.ext_coeff fun w => by
        rw [map_zero]
        by_cases hw : w.toList.length = m + 1
        · rw [A.coeff_polynomial_toNoncommABP (Nat.succ_pos m) w hw, hzero, map_zero]
        · exact (A.toNoncommABP (m + 1) (Nat.succ_pos m)).isHomogeneous_polynomial.coeff_eq_zero hw⟩
  · rintro ⟨hc0, hdeg⟩
    refine FreeAlgebra.ext_coeff fun w => ?_
    rw [map_zero]
    by_cases hw0 : w.toList.length = 0
    · rw [show w = 1 from (FreeMonoid.ofList_toList w).symm.trans
        (congrArg FreeMonoid.ofList (List.length_eq_zero_iff.mp hw0)), coeff_polynomial_one, hc0]
    · by_cases hwle : w.toList.length ≤ A.inner + 1
      · rw [← A.coeff_polynomial_toNoncommABP (d := w.toList.length - 1 + 1)
          (Nat.succ_pos _) w (by omega), hdeg _ (by omega), map_zero]
      · have h := congrFun (congrFun (A.coeff_pathSum_eq_stepProd w.toList) 0)
          (Fin.last (A.inner + 1))
        rw [Matrix.of_apply, FreeMonoid.ofList_toList] at h
        rw [polynomial, h, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun k _ => by
          rw [stepProd_eq_zero_of_lt A w.toList 0 k (by omega), zero_mul]

end GeneralNoncommABP

/-! ### Raz–Shpilka PIT and equivalence for general non-commutative ABPs -/

section GeneralPIT

variable {K : Type*} [Field K]

/-- **Raz–Shpilka deterministic PIT** for unlayered non-homogeneous `GeneralNoncommABP K (Fin n)`.
Checks constant-term vanishing and homogenized layered PIT across degrees `1 .. A.inner + 1`. -/
@[expose] def razShpilkaGeneralIsZero [DecidableEq K] {n : ℕ}
    (A : GeneralNoncommABP K (Fin n)) : Bool :=
  decide (A.constClosure 0 (Fin.last (A.inner + 1)) = 0) &&
    (List.range (A.inner + 1)).all (fun m =>
      razShpilkaIsZero (A.toNoncommABP (m + 1) (Nat.succ_pos m)))

/-- **Raz–Shpilka deterministic equivalence test** for unlayered non-homogeneous
`GeneralNoncommABP K (Fin n)` of possibly different inner sizes. -/
@[expose] def razShpilkaGeneralEquiv [DecidableEq K] {n : ℕ}
    (A B : GeneralNoncommABP K (Fin n)) : Bool :=
  razShpilkaGeneralIsZero (A.add (B.smul (-1)))

end GeneralPIT

end Cslib.Circuits.Arithmetic
