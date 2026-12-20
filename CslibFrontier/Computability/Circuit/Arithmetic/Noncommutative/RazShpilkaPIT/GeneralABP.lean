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
* `GeneralNoncommABP.add` and `GeneralNoncommABP.mul` are built internally via private matrix
  embeddings (`embedMat`) and expose piecewise entry formulas (`add_constWeight_apply`,
  `add_varWeight_apply`, `mul_constWeight_apply`, `mul_varWeight_apply`) so serialized
  polynomial-time modules need not expose the embedding machinery.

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
  rcases A with ⟨nA, cA, vA, hAc, hAv⟩
  rcases B with ⟨nB, cB, vB, hBc, hBv⟩
  dsimp only at hi
  subst hi
  have hc' : cA = cB := Matrix.ext hc
  have hv' : vA = vB := funext fun x => Matrix.ext (hv x)
  subst hc' hv'
  rfl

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
    ∀ (r : ℕ) (i j : Fin N), j.val < i.val + r → (E ^ r) i j = 0 := by
  intro r
  induction r with
  | zero =>
    intro i j hij
    have hne : i ≠ j := fun h => absurd (congrArg Fin.val h) (by omega)
    simp [Matrix.one_apply_ne hne]
  | succ r ih =>
    intro i j hij
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : k ≤ i
    · rw [hE i k hik, zero_mul]
    · have hik' : i.val < k.val := not_le.mp hik
      rw [ih k j (by omega), mul_zero]

private theorem strictUpperTri_pow_eq_zero {S : Type*} [Semiring S] {N : ℕ}
    {E : Matrix (Fin N) (Fin N) S} (hE : ∀ i j : Fin N, j ≤ i → E i j = 0) :
    E ^ N = 0 := by
  ext i j
  exact strictUpperTri_pow_eq_zero_of_lt hE N i j (by omega)

private theorem strictUpperTri_geomSum_fix_left {S : Type*} [Semiring S] {N : ℕ}
    {E : Matrix (Fin N) (Fin N) S} (hE : ∀ i j : Fin N, j ≤ i → E i j = 0) :
    (1 : Matrix (Fin N) (Fin N) S) + E * (∑ r ∈ Finset.range N, E ^ r) =
      ∑ r ∈ Finset.range N, E ^ r := by
  have hES : E * ∑ r ∈ Finset.range N, E ^ r = ∑ r ∈ Finset.range N, E ^ (r + 1) := by
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← pow_succ']
  have h1 : (∑ r ∈ Finset.range (N + 1), E ^ r) =
      (1 : Matrix (Fin N) (Fin N) S) + ∑ r ∈ Finset.range N, E ^ (r + 1) := by
    rw [Finset.sum_range_succ', pow_zero, add_comm]
  rw [hES, ← h1, Finset.sum_range_succ, strictUpperTri_pow_eq_zero hE, add_zero]

private theorem strictUpperTri_eq_geomSum_mul_of_fix {S : Type*} [Semiring S] {N : ℕ}
    {E B T : Matrix (Fin N) (Fin N) S} (hE : ∀ i j : Fin N, j ≤ i → E i j = 0)
    (hfix : B + E * T = T) :
    T = (∑ r ∈ Finset.range N, E ^ r) * B := by
  have hstep : ∀ k : ℕ, T = (∑ r ∈ Finset.range k, E ^ r) * B + E ^ k * T := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc T = (∑ r ∈ Finset.range k, E ^ r) * B + E ^ k * T := ih
        _ = (∑ r ∈ Finset.range k, E ^ r) * B + E ^ k * (B + E * T) := by rw [hfix]
        _ = (∑ r ∈ Finset.range k, E ^ r) * B + (E ^ k * B + E ^ k * (E * T)) := by
          rw [Matrix.mul_add]
        _ = ((∑ r ∈ Finset.range k, E ^ r) * B + E ^ k * B) + E ^ (k + 1) * T := by
          rw [add_assoc, ← Matrix.mul_assoc, ← pow_succ]
        _ = (∑ r ∈ Finset.range (k + 1), E ^ r) * B + E ^ (k + 1) * T := by
          rw [Finset.sum_range_succ, Matrix.add_mul]
  have hN := hstep N
  rw [strictUpperTri_pow_eq_zero hE, Matrix.zero_mul, add_zero] at hN
  exact hN

private theorem edgeMatrix_eq_zero_of_le [Fintype X] (A : GeneralNoncommABP R X)
    (i j : Fin (A.inner + 2)) (hji : j ≤ i) :
    A.edgeMatrix i j = 0 := by
  dsimp only [edgeMatrix, edge, Matrix.of_apply]
  rw [A.constWeight_eq_zero i j hji, map_zero, zero_add]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [A.varWeight_eq_zero x i j hji, zero_smul]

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
  rw [← strictUpperTri_geomSum_fix_left hE, Matrix.add_apply, Matrix.one_apply_eq,
    Matrix.mul_apply]
  have hsum : ∑ k : Fin N, E i k * (∑ r ∈ Finset.range N, E ^ r) k i = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k ≤ i
    · rw [hE i k hki, zero_mul]
    · rw [strictUpperTri_geomSum_eq_zero_of_lt hE (not_le.mp hki), mul_zero]
  rw [hsum, add_zero]

private theorem strictUpperTri_geomSum_add_of_mul_eq_zero {S : Type*} [Semiring S] {N : ℕ}
    (hN : 0 < N) {E₁ E₂ : Matrix (Fin N) (Fin N) S}
    (hE₁ : ∀ i j : Fin N, j ≤ i → E₁ i j = 0)
    (hE₂ : ∀ i j : Fin N, j ≤ i → E₂ i j = 0)
    (h21 : E₂ * E₁ = 0) :
    (∑ r ∈ Finset.range N, (E₁ + E₂) ^ r) =
      (∑ r ∈ Finset.range N, E₁ ^ r) * (∑ r ∈ Finset.range N, E₂ ^ r) := by
  set P₁ := ∑ r ∈ Finset.range N, E₁ ^ r
  set P₂ := ∑ r ∈ Finset.range N, E₂ ^ r
  have hE₂P₁ : E₂ * P₁ = E₂ := by
    rw [Matrix.mul_sum, Finset.sum_eq_single 0]
    · simp
    · intro r _ hr
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
      rw [pow_succ', ← Matrix.mul_assoc, h21, Matrix.zero_mul]
    · intro h
      exact absurd (Finset.mem_range.mpr hN) h
  have hfix : (1 : Matrix (Fin N) (Fin N) S) + (E₁ + E₂) * (P₁ * P₂) = P₁ * P₂ := by
    calc (1 : Matrix (Fin N) (Fin N) S) + (E₁ + E₂) * (P₁ * P₂)
        = (1 + E₂ * P₂) + E₁ * P₁ * P₂ := by
          rw [Matrix.add_mul, ← Matrix.mul_assoc E₁, ← Matrix.mul_assoc E₂, hE₂P₁,
            add_comm (E₁ * P₁ * P₂), add_assoc]
      _ = P₂ + E₁ * P₁ * P₂ := by rw [strictUpperTri_geomSum_fix_left hE₂]
      _ = (1 + E₁ * P₁) * P₂ := by rw [Matrix.add_mul, Matrix.one_mul]
      _ = P₁ * P₂ := by rw [strictUpperTri_geomSum_fix_left hE₁]
  have hsum : ∀ i j : Fin N, j ≤ i → (E₁ + E₂) i j = 0 := fun i j h => by
    rw [Matrix.add_apply, hE₁ i j h, hE₂ i j h, add_zero]
  exact (Matrix.mul_one _).symm.trans (strictUpperTri_eq_geomSum_mul_of_fix hsum hfix).symm

private def indMat {S : Type*} [Semiring S] {M N : ℕ} (ι : Fin M → Fin N) :
    Matrix (Fin N) (Fin M) S :=
  Matrix.of fun i u => if ι u = i then 1 else 0

private def embedMat {S : Type*} [Semiring S] {M N : ℕ} (ι : Fin M → Fin N)
    (A : Matrix (Fin M) (Fin M) S) : Matrix (Fin N) (Fin N) S :=
  indMat ι * A * (indMat ι).transpose

private theorem indMat_transpose_mul_self {S : Type*} [Semiring S] {M N : ℕ}
    {ι : Fin M → Fin N} (hι : Function.Injective ι) :
    (indMat (S := S) ι).transpose * indMat (S := S) ι = 1 := by
  ext u v
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (ι u)]
  · simp [indMat, hι.eq_iff, eq_comm]
  · intro i _ hi
    simp [indMat, Ne.symm hi]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem embedMat_apply {S : Type*} [Semiring S] {M N : ℕ}
    {ι : Fin M → Fin N} (A : Matrix (Fin M) (Fin M) S) (i j : Fin N) :
    embedMat ι A i j =
      ∑ u : Fin M, if ι u = i then ∑ v : Fin M, if ι v = j then A u v else 0 else 0 := by
  simp only [embedMat, Matrix.mul_apply, Matrix.transpose_apply, indMat, Matrix.of_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : ι u = i
  · simp only [hu, ↓reduceIte, one_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : ι v = j <;> simp [hv]
  · simp [hu]

private theorem embedMat_apply_eq {S : Type*} [Semiring S] {M N : ℕ}
    {ι : Fin M → Fin N} (hι : Function.Injective ι)
    (A : Matrix (Fin M) (Fin M) S) (u v : Fin M) :
    embedMat ι A (ι u) (ι v) = A u v := by
  rw [embedMat_apply, Finset.sum_eq_single u]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single v]
    · simp
    · intro w _ hw
      simp [hι.ne hw]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro w _ hw
    simp [hι.ne hw]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem embedMat_apply_of_eq {S : Type*} [Semiring S] {M N : ℕ}
    {ι : Fin M → Fin N} (hι : Function.Injective ι)
    (A : Matrix (Fin M) (Fin M) S) {u v : Fin M} {a b : Fin N}
    (ha : ι u = a) (hb : ι v = b) :
    embedMat ι A a b = A u v := by
  rw [← ha, ← hb, embedMat_apply_eq hι]

private theorem embedMat_apply_of_not_mem_left {S : Type*} [Semiring S] {M N : ℕ}
    {ι : Fin M → Fin N} (A : Matrix (Fin M) (Fin M) S) {i : Fin N} (hi : ∀ u, ι u ≠ i)
    (j : Fin N) : embedMat ι A i j = 0 := by
  rw [embedMat_apply]
  exact Finset.sum_eq_zero fun u _ => by simp [hi u]

private theorem embedMat_apply_of_not_mem_right {S : Type*} [Semiring S] {M N : ℕ}
    {ι : Fin M → Fin N} (A : Matrix (Fin M) (Fin M) S) (i : Fin N) {j : Fin N}
    (hj : ∀ v, ι v ≠ j) : embedMat ι A i j = 0 := by
  rw [embedMat_apply]
  exact Finset.sum_eq_zero fun u _ => by
    split_ifs
    · exact Finset.sum_eq_zero fun v _ => by simp [hj v]
    · rfl

private theorem embedMat_strictUpperTri {S : Type*} [Semiring S] {M N : ℕ}
    {ι : Fin M → Fin N} (hι : StrictMono ι) {A : Matrix (Fin M) (Fin M) S}
    (hA : ∀ u v : Fin M, v ≤ u → A u v = 0) (i j : Fin N) (hji : j ≤ i) :
    embedMat ι A i j = 0 := by
  rw [embedMat_apply]
  refine Finset.sum_eq_zero fun u _ => ?_
  split_ifs with hu
  · refine Finset.sum_eq_zero fun v _ => ?_
    split_ifs with hv
    · exact hA u v (hι.le_iff_le.mp (hv.trans_le (hji.trans_eq hu.symm)))
    · rfl
  · rfl

private theorem embedMat_pow_succ {S : Type*} [Semiring S] {M N : ℕ}
    {ι : Fin M → Fin N} (hι : Function.Injective ι)
    (A : Matrix (Fin M) (Fin M) S) (r : ℕ) :
    (embedMat ι A) ^ (r + 1) = embedMat ι (A ^ (r + 1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ih, embedMat, embedMat]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (indMat ι).transpose (indMat ι), indMat_transpose_mul_self hι,
      Matrix.one_mul, ← Matrix.mul_assoc (A ^ (r + 1)) A, ← pow_succ, ← Matrix.mul_assoc]
    rfl

private theorem geomSum_embedMat_apply_eq {S : Type*} [Semiring S] {M N : ℕ}
    {ι : Fin M → Fin N} (hι : Function.Injective ι) (hMN : M ≤ N)
    {A : Matrix (Fin M) (Fin M) S} (hA : ∀ u v : Fin M, v ≤ u → A u v = 0) (u v : Fin M) :
    (∑ r ∈ Finset.range N, (embedMat ι A) ^ r) (ι u) (ι v) =
      (∑ r ∈ Finset.range M, A ^ r) u v := by
  rw [Matrix.sum_apply, Matrix.sum_apply]
  have hsub : ∑ r ∈ Finset.range N, ((embedMat ι A) ^ r) (ι u) (ι v) =
      ∑ r ∈ Finset.range M, ((embedMat ι A) ^ r) (ι u) (ι v) := by
    symm
    refine Finset.sum_subset (Finset.range_mono hMN) fun r _ hr => ?_
    have hrM : M ≤ r := Nat.not_lt.mp (by simpa using hr)
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by
      have : 0 < M := Nat.pos_of_ne_zero fun h => Fin.elim0 (h ▸ u)
      omega)
    rw [embedMat_pow_succ hι, embedMat_apply_eq hι]
    exact strictUpperTri_pow_eq_zero_of_lt hA (r' + 1) u v (by omega)
  rw [hsub]
  refine Finset.sum_congr rfl fun r _ => ?_
  cases r with
  | zero => simp [Matrix.one_apply, hι.eq_iff]
  | succ r => rw [embedMat_pow_succ hι, embedMat_apply_eq hι]

private theorem geomSum_embedMat_apply_ne_of_not_mem {S : Type*} [Semiring S] {M N : ℕ}
    {ι : Fin M → Fin N} (hι : Function.Injective ι)
    (A : Matrix (Fin M) (Fin M) S) {i j : Fin N} (hij : i ≠ j)
    (hmem : (∀ u, ι u ≠ i) ∨ (∀ v, ι v ≠ j)) :
    (∑ r ∈ Finset.range N, (embedMat ι A) ^ r) i j = 0 := by
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  cases r with
  | zero => simp [Matrix.one_apply_ne hij]
  | succ r =>
    rw [embedMat_pow_succ hι]
    rcases hmem with hi | hj
    · exact embedMat_apply_of_not_mem_left _ hi j
    · exact embedMat_apply_of_not_mem_right _ i hj

private theorem embedMat_edgeMatrix [Fintype X] {N : ℕ} (A : GeneralNoncommABP R X)
    (f : Fin (A.inner + 2) → Fin N) :
    embedMat f A.edgeMatrix = Matrix.of fun i j =>
      algebraMap R (FreeAlgebra R X) (embedMat f A.constWeight i j) +
        ∑ x : X, embedMat f (A.varWeight x) i j • ι R x := by
  ext i j
  dsimp only [Matrix.of_apply, edgeMatrix, edge]
  rw [embedMat_apply, embedMat_apply, map_sum]
  simp_rw [embedMat_apply, Finset.sum_smul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset X)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs
  · rw [map_sum]
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset X)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs
    · simp [Matrix.of_apply, edge]
    · simp
  · simp

private theorem edgeMatrix_combine [Fintype X]
    (A B C : GeneralNoncommABP R X)
    (ι₁ : Fin (A.inner + 2) → Fin (C.inner + 2)) (ι₂ : Fin (B.inner + 2) → Fin (C.inner + 2))
    (hc : C.constWeight = embedMat ι₁ A.constWeight + embedMat ι₂ B.constWeight)
    (hv : ∀ x, C.varWeight x = embedMat ι₁ (A.varWeight x) + embedMat ι₂ (B.varWeight x)) :
    C.edgeMatrix = embedMat ι₁ A.edgeMatrix + embedMat ι₂ B.edgeMatrix := by
  ext i j
  rw [edgeMatrix, Matrix.of_apply, edge, hc, Matrix.add_apply, embedMat_edgeMatrix A ι₁,
    embedMat_edgeMatrix B ι₂, Matrix.add_apply, Matrix.of_apply, Matrix.of_apply, map_add]
  simp_rw [hv, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  ac_rfl

private theorem constClosure_eq_zero_of_lt (A : GeneralNoncommABP R X)
    {i j : Fin (A.inner + 2)} (hji : j < i) :
    A.constClosure i j = 0 :=
  strictUpperTri_geomSum_eq_zero_of_lt A.constWeight_eq_zero hji

/-- Two-vertex general ABP computing the constant polynomial `c`. -/
@[expose] def ofConst (c : R) : GeneralNoncommABP R X where
  inner := 0
  constWeight := Matrix.of fun i j => if i = 0 ∧ j = 1 then c else 0
  varWeight _ := 0
  constWeight_eq_zero i j hji := by fin_cases i <;> fin_cases j <;> simp_all
  varWeight_eq_zero _ _ _ _ := rfl

private theorem polynomial_of_inner_zero [Fintype X] (A : GeneralNoncommABP R X)
    (h0 : A.inner = 0) : A.polynomial = A.edge 0 (Fin.last (A.inner + 1)) := by
  have hpow : A.edgeMatrix ^ 2 = 0 := by
    have := strictUpperTri_pow_eq_zero (edgeMatrix_eq_zero_of_le A)
    simpa [h0] using this
  have hfix : 1 + A.edgeMatrix * (1 + A.edgeMatrix) = 1 + A.edgeMatrix := by
    rw [Matrix.mul_add, Matrix.mul_one, ← sq, hpow, add_zero]
  rw [polynomial, ← eq_pathSum_of_eq_one_add_mul A hfix, Matrix.add_apply]
  have hne : (0 : Fin (A.inner + 2)) ≠ Fin.last (A.inner + 1) := by
    intro h
    have := congrArg Fin.val h
    simp [h0] at this
  rw [Matrix.one_apply_ne hne, zero_add, edgeMatrix, Matrix.of_apply]

/-- `ofConst c` computes the constant polynomial `algebraMap R (FreeAlgebra R X) c`. -/
theorem polynomial_ofConst [Fintype X] (c : R) :
    (ofConst (X := X) c).polynomial = algebraMap R (FreeAlgebra R X) c := by
  rw [polynomial_of_inner_zero _ rfl, edge]
  have hc : (ofConst (X := X) c).constWeight 0 (Fin.last ((ofConst (X := X) c).inner + 1)) = c :=
    rfl
  have hv : ∀ x : X, (ofConst (X := X) c).varWeight x 0
      (Fin.last ((ofConst (X := X) c).inner + 1)) = 0 := fun _ => rfl
  simp [hc, hv]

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
  rw [polynomial_of_inner_zero _ rfl, edge]
  have hc : (ofVar (R := R) x).constWeight 0 (Fin.last ((ofVar (R := R) x).inner + 1)) = 0 := rfl
  have hv : ∀ y : X, (ofVar (R := R) x).varWeight y 0
      (Fin.last ((ofVar (R := R) x).inner + 1)) = if y = x then 1 else 0 := fun y => by
    change (if y = x ∧ (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 then (1 : R) else 0) = _
    simp
  simp [hc, hv]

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
  -- Express `(A.smul c).edgeMatrix` as left multiplication by a diagonal matrix `D`
  let D : Matrix (Fin (A.inner + 2)) (Fin (A.inner + 2)) (FreeAlgebra R X) :=
    Matrix.diagonal fun i => if i = 0 then algebraMap R (FreeAlgebra R X) c else 1
  let E' : Matrix (Fin (A.inner + 2)) (Fin (A.inner + 2)) (FreeAlgebra R X) :=
    (A.smul c).edgeMatrix
  have hE : E' = D * A.edgeMatrix := by
    ext i j
    dsimp only [E', D]
    rw [Matrix.diagonal_mul]
    change algebraMap R (FreeAlgebra R X)
        (if i = 0 then c * A.constWeight i j else A.constWeight i j) +
      ∑ x : X, (if i = 0 then c * A.varWeight x i j else A.varWeight x i j) • ι R x =
      (if i = 0 then algebraMap R (FreeAlgebra R X) c else 1) * A.edgeMatrix i j
    rw [edgeMatrix, Matrix.of_apply, edge]
    split_ifs with hi
    · rw [map_mul, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by rw [mul_smul, Algebra.smul_def]
    · rw [one_mul]
  -- Since column `0` of `A.edgeMatrix` is zero, `A.edgeMatrix * D = A.edgeMatrix`
  have hED : A.edgeMatrix * D = A.edgeMatrix := by
    ext i j
    dsimp only [D]
    rw [Matrix.mul_diagonal]
    split_ifs with hj
    · subst hj
      rw [edgeMatrix_eq_zero_of_le A i 0 (Fin.zero_le i), zero_mul]
    · rw [mul_one]
  have hpow : ∀ r : ℕ, (D * A.edgeMatrix) ^ (r + 1) = D * A.edgeMatrix ^ (r + 1) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', ih, ← Matrix.mul_assoc, Matrix.mul_assoc D, hED, Matrix.mul_assoc, ← pow_succ']
  -- Factor `D` out of every positive path length at entry `(0, last)`
  have hne : (0 : Fin (A.inner + 2)) ≠ Fin.last (A.inner + 1) := Fin.ne_of_lt Fin.last_pos
  change (∑ r ∈ Finset.range (A.inner + 2), E' ^ r) 0 (Fin.last (A.inner + 1)) =
    c • (∑ r ∈ Finset.range (A.inner + 2), A.edgeMatrix ^ r) 0 (Fin.last (A.inner + 1))
  rw [hE, Matrix.sum_apply, Matrix.sum_apply,
    Finset.sum_range_succ' (fun r => ((D * A.edgeMatrix) ^ r) 0 (Fin.last (A.inner + 1))),
    Finset.sum_range_succ' (fun r => (A.edgeMatrix ^ r) 0 (Fin.last (A.inner + 1))),
    pow_zero, pow_zero, Matrix.one_apply_ne hne, add_zero, add_zero, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hpow]
  dsimp only [D]
  rw [Matrix.diagonal_mul]
  simp only [↓reduceIte, Algebra.smul_def]

private theorem sum_fin_inner_split {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : Fin (n + 2) → M) :
    ∑ k : Fin (n + 2), f k =
      f 0 + (∑ k : Fin n, f ⟨k.val + 1, by omega⟩) + f (Fin.last (n + 1)) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Fin.castSucc_zero, add_assoc]
  rfl

private def addLeftIdx (n1 n2 : ℕ) : Fin (n1 + 2) → Fin (n1 + n2 + 2) :=
  fun u => if u.val ≤ n1 then ⟨u.val, by omega⟩ else Fin.last (n1 + n2 + 1)

private def addRightIdx (n1 n2 : ℕ) : Fin (n2 + 2) → Fin (n1 + n2 + 2) :=
  fun v => if v.val = 0 then 0 else if v.val ≤ n2 then ⟨n1 + v.val, by omega⟩
    else Fin.last (n1 + n2 + 1)

private theorem addLeftIdx_zero (n1 n2 : ℕ) : addLeftIdx n1 n2 0 = 0 :=
  Fin.ext (by simp [addLeftIdx])

private theorem addLeftIdx_last (n1 n2 : ℕ) :
    addLeftIdx n1 n2 (Fin.last (n1 + 1)) = Fin.last (n1 + n2 + 1) :=
  Fin.ext (by simp [addLeftIdx])

private theorem addRightIdx_zero (n1 n2 : ℕ) : addRightIdx n1 n2 0 = 0 :=
  Fin.ext (by simp [addRightIdx])

private theorem addRightIdx_last (n1 n2 : ℕ) :
    addRightIdx n1 n2 (Fin.last (n2 + 1)) = Fin.last (n1 + n2 + 1) :=
  Fin.ext (by simp [addRightIdx])

private theorem addLeftIdx_strictMono (n1 n2 : ℕ) : StrictMono (addLeftIdx n1 n2) := by
  intro a b hab
  have hab' : a.val < b.val := hab
  change (addLeftIdx n1 n2 a).val < (addLeftIdx n1 n2 b).val
  dsimp only [addLeftIdx]
  split_ifs <;> simp only [Fin.val_last] <;> omega

private theorem addRightIdx_strictMono (n1 n2 : ℕ) : StrictMono (addRightIdx n1 n2) := by
  intro a b hab
  have hab' : a.val < b.val := hab
  change (addRightIdx n1 n2 a).val < (addRightIdx n1 n2 b).val
  dsimp only [addRightIdx]
  split_ifs <;> simp only [Fin.val_zero, Fin.val_last] <;> omega

private theorem addLeftIdx_not_mem (n1 n2 : ℕ) {k : Fin (n1 + n2 + 2)}
    (hk1 : ¬ k.val ≤ n1) (hk2 : k.val ≤ n1 + n2) (u : Fin (n1 + 2)) :
    addLeftIdx n1 n2 u ≠ k := by
  intro hu
  have hv := congrArg Fin.val hu
  dsimp only [addLeftIdx] at hv
  split_ifs at hv <;> simp only [Fin.val_last] at hv <;> omega

private theorem addRightIdx_not_mem (n1 n2 : ℕ) {k : Fin (n1 + n2 + 2)}
    (hk0 : k.val ≠ 0) (hk1 : k.val ≤ n1) (v : Fin (n2 + 2)) :
    addRightIdx n1 n2 v ≠ k := by
  intro hv
  have hv' := congrArg Fin.val hv
  dsimp only [addRightIdx] at hv'
  split_ifs at hv' <;> simp only [Fin.val_zero, Fin.val_last] at hv' <;> omega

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

private theorem embedMat_add_apply {S : Type*} [Semiring S] {n1 n2 : ℕ}
    {W₁ : Matrix (Fin (n1 + 2)) (Fin (n1 + 2)) S}
    {W₂ : Matrix (Fin (n2 + 2)) (Fin (n2 + 2)) S}
    (h1tri : ∀ i j : Fin (n1 + 2), j ≤ i → W₁ i j = 0)
    (h2tri : ∀ i j : Fin (n2 + 2), j ≤ i → W₂ i j = 0)
    (i j : Fin (n1 + n2 + 2)) :
    (embedMat (addLeftIdx n1 n2) W₁ + embedMat (addRightIdx n1 n2) W₂) i j =
      addEntry W₁ W₂ i j := by
  have h1m := addLeftIdx_strictMono n1 n2
  have h2m := addRightIdx_strictMono n1 n2
  rw [Matrix.add_apply]
  dsimp only [addEntry]
  by_cases hij : i.val < j.val
  · simp only [hij, ↓reduceIte]
    have hjlt := j.isLt
    have hL : ∀ (k : Fin (n1 + n2 + 2)) (_ : k.val ≤ n1),
        addLeftIdx n1 n2 ⟨k.val, by omega⟩ = k := fun _ hk => Fin.ext (by simp [addLeftIdx, hk])
    have hR : ∀ (k : Fin (n1 + n2 + 2)) (_ : ¬ k.val ≤ n1) (_ : k.val ≤ n1 + n2),
        addRightIdx n1 n2 ⟨k.val - n1, by omega⟩ = k := fun k hk1 hk2 => by
      have hne0 : k.val - n1 ≠ 0 := by omega
      have hle2 : k.val - n1 ≤ n2 := by omega
      refine Fin.ext ?_
      simp only [addRightIdx, hne0, hle2, ↓reduceIte]
      omega
    have hLl : ¬ j.val ≤ n1 + n2 → addLeftIdx n1 n2 (Fin.last (n1 + 1)) = j := fun hj => by
      refine Fin.ext ?_
      simp only [addLeftIdx_last, Fin.val_last]
      omega
    have hRl : ¬ j.val ≤ n1 + n2 → addRightIdx n1 n2 (Fin.last (n2 + 1)) = j := fun hj => by
      refine Fin.ext ?_
      simp only [addRightIdx_last, Fin.val_last]
      omega
    have hL0 : i.val = 0 → addLeftIdx n1 n2 0 = i := fun hi => Fin.ext (by simp [addLeftIdx, hi])
    have hR0 : i.val = 0 → addRightIdx n1 n2 0 = i := fun hi => Fin.ext (by simp [addRightIdx, hi])
    split_ifs with hi0 hj1 hj2 hi1 hj1' hj2' hi2 hj1'' hj2''
    · rw [embedMat_apply_of_eq h1m.injective W₁ (hL0 hi0) (hL j hj1),
        embedMat_apply_of_not_mem_right W₂ _ (addRightIdx_not_mem n1 n2 (by omega) hj1), add_zero]
    · rw [embedMat_apply_of_not_mem_right W₁ _ (addLeftIdx_not_mem n1 n2 hj1 hj2), zero_add,
        embedMat_apply_of_eq h2m.injective W₂ (hR0 hi0) (hR j hj1 hj2)]
    · rw [embedMat_apply_of_eq h1m.injective W₁ (hL0 hi0) (hLl hj2),
        embedMat_apply_of_eq h2m.injective W₂ (hR0 hi0) (hRl hj2)]
    · rw [embedMat_apply_of_eq h1m.injective W₁ (hL i hi1) (hL j hj1'),
        embedMat_apply_of_not_mem_left W₂ (addRightIdx_not_mem n1 n2 hi0 hi1), add_zero]
    · rw [embedMat_apply_of_not_mem_right W₁ _ (addLeftIdx_not_mem n1 n2 hj1' hj2'),
        embedMat_apply_of_not_mem_left W₂ (addRightIdx_not_mem n1 n2 hi0 hi1), add_zero]
    · rw [embedMat_apply_of_eq h1m.injective W₁ (hL i hi1) (hLl hj2'),
        embedMat_apply_of_not_mem_left W₂ (addRightIdx_not_mem n1 n2 hi0 hi1), add_zero]
    · omega
    · rw [embedMat_apply_of_not_mem_left W₁ (addLeftIdx_not_mem n1 n2 hi1 hi2), zero_add,
        embedMat_apply_of_eq h2m.injective W₂ (hR i hi1 hi2) (hR j hj1'' hj2'')]
    · rw [embedMat_apply_of_not_mem_left W₁ (addLeftIdx_not_mem n1 n2 hi1 hi2), zero_add,
        embedMat_apply_of_eq h2m.injective W₂ (hR i hi1 hi2) (hRl hj2'')]
    · omega
  · simp only [hij, ↓reduceIte]
    have hji : j ≤ i := Fin.mk_le_mk.mpr (Nat.not_lt.mp hij)
    rw [embedMat_strictUpperTri h1m h1tri i j hji,
      embedMat_strictUpperTri h2m h2tri i j hji, add_zero]

private def combine (A B : GeneralNoncommABP R X) (nOut : ℕ)
    (ι₁ : Fin (A.inner + 2) → Fin (nOut + 2)) (ι₂ : Fin (B.inner + 2) → Fin (nOut + 2))
    (h1m : StrictMono ι₁) (h2m : StrictMono ι₂) : GeneralNoncommABP R X where
  inner := nOut
  constWeight := embedMat ι₁ A.constWeight + embedMat ι₂ B.constWeight
  varWeight x := embedMat ι₁ (A.varWeight x) + embedMat ι₂ (B.varWeight x)
  constWeight_eq_zero i j hji := by
    rw [Matrix.add_apply, embedMat_strictUpperTri h1m A.constWeight_eq_zero i j hji,
      embedMat_strictUpperTri h2m B.constWeight_eq_zero i j hji, add_zero]
  varWeight_eq_zero x i j hji := by
    rw [Matrix.add_apply, embedMat_strictUpperTri h1m (A.varWeight_eq_zero x) i j hji,
      embedMat_strictUpperTri h2m (B.varWeight_eq_zero x) i j hji, add_zero]

private theorem pathSum_combine [Fintype X] (A B : GeneralNoncommABP R X) (nOut : ℕ)
    (ι₁ : Fin (A.inner + 2) → Fin (nOut + 2)) (ι₂ : Fin (B.inner + 2) → Fin (nOut + 2))
    (h1m : StrictMono ι₁) (h2m : StrictMono ι₂)
    (h21 : embedMat ι₂ B.edgeMatrix * embedMat ι₁ A.edgeMatrix = 0) :
    (combine A B nOut ι₁ ι₂ h1m h2m).pathSum =
      (∑ r ∈ Finset.range (nOut + 2), (embedMat ι₁ A.edgeMatrix) ^ r) *
        (∑ r ∈ Finset.range (nOut + 2), (embedMat ι₂ B.edgeMatrix) ^ r) := by
  change ∑ r ∈ Finset.range (nOut + 2), (combine A B nOut ι₁ ι₂ h1m h2m).edgeMatrix ^ r = _
  rw [edgeMatrix_combine A B (combine A B nOut ι₁ ι₂ h1m h2m) ι₁ ι₂ rfl (fun _ => rfl)]
  exact strictUpperTri_geomSum_add_of_mul_eq_zero (by omega)
    (embedMat_strictUpperTri h1m (edgeMatrix_eq_zero_of_le A))
    (embedMat_strictUpperTri h2m (edgeMatrix_eq_zero_of_le B)) h21

/-- Direct-sum addition `A + B` of two `GeneralNoncommABP`s sharing the same source and sink. -/
def add (A B : GeneralNoncommABP R X) : GeneralNoncommABP R X :=
  combine A B (A.inner + B.inner) (addLeftIdx A.inner B.inner) (addRightIdx A.inner B.inner)
    (addLeftIdx_strictMono A.inner B.inner) (addRightIdx_strictMono A.inner B.inner)

/-- The direct sum `A.add B` has `A.inner + B.inner` internal vertices. -/
theorem add_inner (A B : GeneralNoncommABP R X) : (A.add B).inner = A.inner + B.inner := by
  rfl

/-- Entrywise characterization of `(A.add B).constWeight`. -/
theorem add_constWeight_apply (A B : GeneralNoncommABP R X)
    (i j : Fin (A.inner + B.inner + 2)) :
    (A.add B).constWeight ⟨i.val, (A.add_inner B).symm ▸ i.isLt⟩
        ⟨j.val, (A.add_inner B).symm ▸ j.isLt⟩ =
      addEntry A.constWeight B.constWeight i j :=
  embedMat_add_apply A.constWeight_eq_zero B.constWeight_eq_zero i j

/-- Entrywise characterization of `(A.add B).varWeight x`. -/
theorem add_varWeight_apply (A B : GeneralNoncommABP R X) (x : X)
    (i j : Fin (A.inner + B.inner + 2)) :
    (A.add B).varWeight x ⟨i.val, (A.add_inner B).symm ▸ i.isLt⟩
        ⟨j.val, (A.add_inner B).symm ▸ j.isLt⟩ =
      addEntry (A.varWeight x) (B.varWeight x) i j :=
  embedMat_add_apply (A.varWeight_eq_zero x) (B.varWeight_eq_zero x) i j

/-- Direct-sum addition computes the sum of polynomials:
`(A.add B).polynomial = A.polynomial + B.polynomial`. -/
theorem polynomial_add [Fintype X] (A B : GeneralNoncommABP R X) :
    (A.add B).polynomial = A.polynomial + B.polynomial := by
  let ι₁ := addLeftIdx A.inner B.inner
  let ι₂ := addRightIdx A.inner B.inner
  have h1m := addLeftIdx_strictMono A.inner B.inner
  have h2m := addRightIdx_strictMono A.inner B.inner
  have hE₁ := embedMat_strictUpperTri h1m (edgeMatrix_eq_zero_of_le A)
  have hE₂ := embedMat_strictUpperTri h2m (edgeMatrix_eq_zero_of_le B)
  -- The embedded blocks satisfy `E₂ * E₁ = 0` so the path sum factors as `P₁ * P₂`
  have h21 : embedMat ι₂ B.edgeMatrix * embedMat ι₁ A.edgeMatrix = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk0 : k.val = 0
    · obtain rfl : k = 0 := Fin.ext hk0
      rw [hE₂ i 0 (Fin.zero_le i), zero_mul]
    · by_cases hk1 : k.val ≤ A.inner
      · rw [embedMat_apply_of_not_mem_right B.edgeMatrix i (addRightIdx_not_mem _ _ hk0 hk1),
          zero_mul]
      · by_cases hk2 : k.val ≤ A.inner + B.inner
        · rw [embedMat_apply_of_not_mem_left A.edgeMatrix (addLeftIdx_not_mem _ _ hk1 hk2) j,
            mul_zero]
        · obtain rfl : k = Fin.last (A.inner + B.inner + 1) :=
            Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp k.isLt) (Nat.not_le.mp hk2))
          rw [hE₁ _ j (Fin.le_last j), mul_zero]
  -- Only the endpoints `k = 0` and `k = last` contribute to `(P₁ * P₂) 0 last`
  have hA := geomSum_embedMat_apply_eq h1m.injective (by omega) (edgeMatrix_eq_zero_of_le A) 0
    (Fin.last (A.inner + 1))
  have hB := geomSum_embedMat_apply_eq h2m.injective (by omega) (edgeMatrix_eq_zero_of_le B) 0
    (Fin.last (B.inner + 1))
  rw [addLeftIdx_zero, addLeftIdx_last] at hA
  rw [addRightIdx_zero, addRightIdx_last] at hB
  change (combine A B (A.inner + B.inner) ι₁ ι₂ h1m h2m).pathSum
      (0 : Fin (A.inner + B.inner + 2)) (Fin.last (A.inner + B.inner + 1)) = _
  rw [pathSum_combine A B _ ι₁ ι₂ h1m h2m h21, Matrix.mul_apply,
    Finset.sum_eq_add (0 : Fin (A.inner + B.inner + 2)) (Fin.last (A.inner + B.inner + 1))]
  · rw [strictUpperTri_geomSum_diag hE₁ 0, one_mul, strictUpperTri_geomSum_diag hE₂ _, mul_one,
      hA, hB, add_comm]
    rfl
  · exact Fin.ne_of_lt Fin.last_pos
  · rintro k _ ⟨hk0, hklast⟩
    have hk0' : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
    have hklast' : k.val ≤ A.inner + B.inner :=
      Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt)
        (fun h => hklast (Fin.ext h)))
    by_cases hk1 : k.val ≤ A.inner
    · rw [geomSum_embedMat_apply_ne_of_not_mem h2m.injective _ hklast
        (Or.inl (addRightIdx_not_mem _ _ hk0' hk1)), mul_zero]
    · rw [geomSum_embedMat_apply_ne_of_not_mem h1m.injective _ (Ne.symm hk0)
        (Or.inr (addLeftIdx_not_mem _ _ hk1 hklast')), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun h => absurd (Finset.mem_univ _) h

private def mulLeftIdx (n1 n2 : ℕ) : Fin (n1 + 2) → Fin (n1 + n2 + 1 + 2) :=
  fun u => ⟨u.val, by omega⟩

private def mulRightIdx (n1 n2 : ℕ) : Fin (n2 + 2) → Fin (n1 + n2 + 1 + 2) :=
  fun v => ⟨n1 + 1 + v.val, by omega⟩

private theorem mulLeftIdx_strictMono (n1 n2 : ℕ) : StrictMono (mulLeftIdx n1 n2) :=
  fun _ _ h => h

private theorem mulRightIdx_strictMono (n1 n2 : ℕ) : StrictMono (mulRightIdx n1 n2) :=
  fun _ _ h => Nat.add_lt_add_left h (n1 + 1)

private theorem mulLeftIdx_not_mem (n1 n2 : ℕ) {k : Fin (n1 + n2 + 1 + 2)}
    (hk : ¬ k.val ≤ n1 + 1) (u : Fin (n1 + 2)) : mulLeftIdx n1 n2 u ≠ k := by
  intro hu
  have := congrArg Fin.val hu
  dsimp only [mulLeftIdx] at this
  omega

private theorem mulRightIdx_not_mem (n1 n2 : ℕ) {k : Fin (n1 + n2 + 1 + 2)}
    (hk : k.val < n1 + 1) (v : Fin (n2 + 2)) : mulRightIdx n1 n2 v ≠ k := by
  intro hv
  have := congrArg Fin.val hv
  dsimp only [mulRightIdx] at this
  omega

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

private theorem embedMat_mul_apply {S : Type*} [Semiring S] {n1 n2 : ℕ}
    {W₁ : Matrix (Fin (n1 + 2)) (Fin (n1 + 2)) S}
    {W₂ : Matrix (Fin (n2 + 2)) (Fin (n2 + 2)) S}
    (h1tri : ∀ i j : Fin (n1 + 2), j ≤ i → W₁ i j = 0)
    (h2tri : ∀ i j : Fin (n2 + 2), j ≤ i → W₂ i j = 0)
    (i j : Fin (n1 + n2 + 1 + 2)) :
    (embedMat (mulLeftIdx n1 n2) W₁ + embedMat (mulRightIdx n1 n2) W₂) i j =
      mulEntry W₁ W₂ i j := by
  have h1m := mulLeftIdx_strictMono n1 n2
  have h2m := mulRightIdx_strictMono n1 n2
  rw [Matrix.add_apply]
  dsimp only [mulEntry]
  by_cases hij : i.val < j.val
  · simp only [hij, ↓reduceIte]
    have hL : ∀ (k : Fin (n1 + n2 + 1 + 2)) (_ : k.val ≤ n1 + 1),
        mulLeftIdx n1 n2 ⟨k.val, by omega⟩ = k := fun _ _ => Fin.ext rfl
    have hR : ∀ (k : Fin (n1 + n2 + 1 + 2)) (_ : n1 + 1 ≤ k.val),
        mulRightIdx n1 n2 ⟨k.val - (n1 + 1), by
          have := k.isLt
          omega⟩ = k := fun k hk => by
      refine Fin.ext ?_
      simp only [mulRightIdx]
      omega
    split_ifs with hi hj hip
    · rw [embedMat_apply_of_eq h1m.injective W₁ (hL i hi) (hL j hj),
        embedMat_apply_of_not_mem_left W₂ (mulRightIdx_not_mem n1 n2 (by omega)), add_zero]
    · have hiR : mulRightIdx n1 n2 0 = i := by
        refine Fin.ext ?_
        simp only [mulRightIdx, Fin.val_zero]
        omega
      rw [embedMat_apply_of_not_mem_right W₁ _ (mulLeftIdx_not_mem n1 n2 hj), zero_add,
        embedMat_apply_of_eq h2m.injective W₂ hiR (hR j (by omega))]
    · rw [embedMat_apply_of_not_mem_right W₁ _ (mulLeftIdx_not_mem n1 n2 hj),
        embedMat_apply_of_not_mem_left W₂ (mulRightIdx_not_mem n1 n2 (by omega)), add_zero]
    · rw [embedMat_apply_of_not_mem_left W₁ (mulLeftIdx_not_mem n1 n2 hi), zero_add,
        embedMat_apply_of_eq h2m.injective W₂ (hR i (by omega)) (hR j (by omega))]
  · simp only [hij, ↓reduceIte]
    have hji : j ≤ i := Fin.mk_le_mk.mpr (Nat.not_lt.mp hij)
    rw [embedMat_strictUpperTri h1m h1tri i j hji,
      embedMat_strictUpperTri h2m h2tri i j hji, add_zero]

/-- Series composition `A * B` of two `GeneralNoncommABP`s, identifying `A`'s sink with `B`'s
source at internal vertex `A.inner + 1`. -/
def mul (A B : GeneralNoncommABP R X) : GeneralNoncommABP R X :=
  combine A B (A.inner + B.inner + 1) (mulLeftIdx A.inner B.inner) (mulRightIdx A.inner B.inner)
    (mulLeftIdx_strictMono A.inner B.inner) (mulRightIdx_strictMono A.inner B.inner)

/-- The series composition `A.mul B` has `A.inner + B.inner + 1` internal vertices. -/
theorem mul_inner (A B : GeneralNoncommABP R X) : (A.mul B).inner = A.inner + B.inner + 1 := by
  rfl

/-- Entrywise characterization of `(A.mul B).constWeight`. -/
theorem mul_constWeight_apply (A B : GeneralNoncommABP R X)
    (i j : Fin (A.inner + B.inner + 1 + 2)) :
    (A.mul B).constWeight ⟨i.val, (A.mul_inner B).symm ▸ i.isLt⟩
        ⟨j.val, (A.mul_inner B).symm ▸ j.isLt⟩ =
      mulEntry A.constWeight B.constWeight i j :=
  embedMat_mul_apply A.constWeight_eq_zero B.constWeight_eq_zero i j

/-- Entrywise characterization of `(A.mul B).varWeight x`. -/
theorem mul_varWeight_apply (A B : GeneralNoncommABP R X) (x : X)
    (i j : Fin (A.inner + B.inner + 1 + 2)) :
    (A.mul B).varWeight x ⟨i.val, (A.mul_inner B).symm ▸ i.isLt⟩
        ⟨j.val, (A.mul_inner B).symm ▸ j.isLt⟩ =
      mulEntry (A.varWeight x) (B.varWeight x) i j :=
  embedMat_mul_apply (A.varWeight_eq_zero x) (B.varWeight_eq_zero x) i j

/-- Series composition computes the non-commutative product of polynomials:
`(A.mul B).polynomial = A.polynomial * B.polynomial`. -/
theorem polynomial_mul [Fintype X] (A B : GeneralNoncommABP R X) :
    (A.mul B).polynomial = A.polynomial * B.polynomial := by
  let ι₁ := mulLeftIdx A.inner B.inner
  let ι₂ := mulRightIdx A.inner B.inner
  have h1m := mulLeftIdx_strictMono A.inner B.inner
  have h2m := mulRightIdx_strictMono A.inner B.inner
  have hE₁ := embedMat_strictUpperTri h1m (edgeMatrix_eq_zero_of_le A)
  let p : Fin (A.inner + B.inner + 1 + 2) := ⟨A.inner + 1, by omega⟩
  have hpL : ι₁ (Fin.last (A.inner + 1)) = p := Fin.ext rfl
  have hpR : ι₂ 0 = p := Fin.ext (by simp [ι₂, mulRightIdx, p])
  -- The embedded blocks satisfy `E₂ * E₁ = 0` so the path sum factors as `P₁ * P₂`
  have h21 : embedMat ι₂ B.edgeMatrix * embedMat ι₁ A.edgeMatrix = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k.val < A.inner + 1
    · rw [embedMat_apply_of_not_mem_right B.edgeMatrix i (mulRightIdx_not_mem _ _ hk), zero_mul]
    · by_cases hkp : k.val = A.inner + 1
      · obtain rfl : k = p := Fin.ext hkp
        by_cases hj : j.val ≤ A.inner + 1
        · rw [hE₁ p j (Fin.mk_le_mk.mpr hj), mul_zero]
        · rw [embedMat_apply_of_not_mem_right A.edgeMatrix p (mulLeftIdx_not_mem _ _ hj), mul_zero]
      · rw [embedMat_apply_of_not_mem_left A.edgeMatrix (mulLeftIdx_not_mem _ _ (by omega)) j,
          mul_zero]
  -- Every source-to-sink path passes through the unique glue vertex `p`
  change (combine A B (A.inner + B.inner + 1) ι₁ ι₂ h1m h2m).pathSum
      (0 : Fin (A.inner + B.inner + 1 + 2)) (Fin.last (A.inner + B.inner + 1 + 1)) = _
  rw [pathSum_combine A B _ ι₁ ι₂ h1m h2m h21, Matrix.mul_apply, Finset.sum_eq_single p]
  · have hL0 : ι₁ 0 = 0 := Fin.ext rfl
    have hRlast : ι₂ (Fin.last (B.inner + 1)) = Fin.last (A.inner + B.inner + 1 + 1) := by
      refine Fin.ext ?_
      simp only [ι₂, mulRightIdx, Fin.val_last]
      omega
    rw [← hL0, ← hpL, geomSum_embedMat_apply_eq h1m.injective (by omega)
        (edgeMatrix_eq_zero_of_le A),
      hpL, ← hpR, ← hRlast, geomSum_embedMat_apply_eq h2m.injective (by omega)
        (edgeMatrix_eq_zero_of_le B)]
    rfl
  · intro k _ hkp
    have hkp' : k.val ≠ A.inner + 1 := fun h => hkp (Fin.ext h)
    by_cases hk : k.val < A.inner + 1
    · have hk_lt_last : k < Fin.last (A.inner + B.inner + 1 + 1) :=
        Fin.lt_def.mpr (by
          simp only [Fin.val_last]
          omega)
      rw [geomSum_embedMat_apply_ne_of_not_mem h2m.injective _
        (Fin.ne_of_lt hk_lt_last) (Or.inl (mulRightIdx_not_mem _ _ hk)), mul_zero]
    · have h0_lt_k : (0 : Fin (A.inner + B.inner + 1 + 2)) < k :=
        Fin.lt_def.mpr (by
          simp only [Fin.val_zero]
          omega)
      rw [geomSum_embedMat_apply_ne_of_not_mem h1m.injective _
        (Fin.ne_of_lt h0_lt_k) (Or.inr (mulLeftIdx_not_mem _ _ (by omega))), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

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

private theorem coeff_one_edge_mul [Fintype X] (A : GeneralNoncommABP R X)
    (i k : Fin (A.inner + 2)) (q : FreeAlgebra R X) :
    coeff (1 : FreeMonoid X) (A.edge i k * q) =
      A.constWeight i k * coeff (1 : FreeMonoid X) q := by
  rw [edge, add_mul, ← Algebra.smul_def, Finset.sum_mul, map_add, map_smul, smul_eq_mul, map_sum]
  have h0 : ∑ x : X, coeff (1 : FreeMonoid X) ((A.varWeight x i k • ι R x) * q) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [smul_mul_assoc, map_smul, coeff_mul, FreeMonoid.toList_one, List.length_nil]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, List.take_nil, List.drop_nil]
    have hι : coeff (1 : FreeMonoid X) (ι R x) = 0 := by
      rw [coeff_ι, Finsupp.single_eq_of_ne (freeMonoid_ne_of_length_ne (by simp))]
    change A.varWeight x i k • (coeff (1 : FreeMonoid X) (ι R x) * coeff (1 : FreeMonoid X) q) = 0
    rw [hι, zero_mul, smul_zero]
  rw [h0, add_zero]

private theorem coeff_of_mul_edge_mul [Fintype X] (A : GeneralNoncommABP R X)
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
    -- Constant term satisfies the fixed-point equation `1 + constWeight * M = M`
    rw [stepProd, Matrix.one_mul]
    have hfix : (1 : Matrix (Fin (A.inner + 2)) (Fin (A.inner + 2)) R) +
        A.constWeight * Matrix.of (fun i j => coeff (1 : FreeMonoid X) (A.pathSum i j)) =
        Matrix.of (fun i j => coeff (1 : FreeMonoid X) (A.pathSum i j)) := by
      ext i j
      have hA := congrFun (congrFun (one_add_edgeMatrix_mul_pathSum A) i) j
      have hc := congrArg (coeff (1 : FreeMonoid X)) hA
      rw [Matrix.add_apply, Matrix.mul_apply, map_add, map_sum] at hc
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, ← hc]
      congr 1
      · by_cases hij : i = j
        · subst hij
          simp [coeff_one]
        · simp [Matrix.one_apply_ne hij]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.of_apply, edgeMatrix, Matrix.of_apply, coeff_one_edge_mul]
    have h := strictUpperTri_eq_geomSum_mul_of_fix A.constWeight_eq_zero hfix
    simpa [constClosure] using h
  | cons x xs ih =>
    -- Inductive step: extract coefficient of `x :: xs` via `varWeight x * M' + constWeight * M = M`
    let M := Matrix.of (fun i j => coeff (FreeMonoid.ofList (x :: xs)) (A.pathSum i j))
    let M' := Matrix.of (fun i j => coeff (FreeMonoid.ofList xs) (A.pathSum i j))
    have hfix : A.varWeight x * M' + A.constWeight * M = M := by
      ext i j
      have hA := congrFun (congrFun (one_add_edgeMatrix_mul_pathSum A) i) j
      have hc := congrArg (coeff (FreeMonoid.ofList (x :: xs))) hA
      rw [Matrix.add_apply, Matrix.mul_apply, map_add, map_sum] at hc
      have h10 : coeff (FreeMonoid.ofList (x :: xs))
          ((1 : Matrix (Fin (A.inner + 2)) (Fin (A.inner + 2)) (FreeAlgebra R X)) i j) = 0 := by
        by_cases hij : i = j
        · subst hij
          rw [Matrix.one_apply_eq, coeff_one,
            Finsupp.single_eq_of_ne (freeMonoid_ne_of_length_ne (by simp))]
        · rw [Matrix.one_apply_ne hij, map_zero]
      rw [h10, zero_add] at hc
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, add_comm, ← Finset.sum_add_distrib]
      dsimp only [M, M', Matrix.of_apply]
      rw [← hc]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [edgeMatrix, Matrix.of_apply, FreeMonoid.ofList_cons, coeff_of_mul_edge_mul]
    have hM := strictUpperTri_eq_geomSum_mul_of_fix A.constWeight_eq_zero hfix
    calc M = A.constClosure * (A.varWeight x * M') := hM
      _ = A.constClosure * (A.varWeight x * (stepProd A xs * A.constClosure)) := by
          dsimp only [M']
          rw [ih]
      _ = stepProd A (x :: xs) * A.constClosure := by
          rw [stepProd, Matrix.mul_assoc, Matrix.mul_assoc]

private theorem stepProd_col_zero (A : GeneralNoncommABP R X) {xs : List X} (hne : xs ≠ [])
    (i : Fin (A.inner + 2)) : stepProd A xs i 0 = 0 := by
  induction xs generalizing i with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil =>
      rw [stepProd, stepProd, Matrix.mul_one, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ => by
        rw [A.varWeight_eq_zero x k 0 (Fin.zero_le k), mul_zero]
    | cons y ys =>
      rw [stepProd, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ => by rw [ih (List.cons_ne_nil y ys) k, mul_zero]

private theorem constClosure_mul_varWeight_last (A : GeneralNoncommABP R X) (x : X)
    (j : Fin (A.inner + 2)) :
    (A.constClosure * A.varWeight x) (Fin.last (A.inner + 1)) j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k = Fin.last (A.inner + 1)
  · subst hk
    rw [A.varWeight_eq_zero x (Fin.last (A.inner + 1)) j (Fin.le_last j), mul_zero]
  · have hlt : k < Fin.last (A.inner + 1) := lt_of_le_of_ne (Fin.le_last k) hk
    rw [constClosure_eq_zero_of_lt A hlt, zero_mul]

private theorem constClosure_mul_varWeight_mul_constClosure_last (A : GeneralNoncommABP R X) (x : X)
    (j : Fin (A.inner + 2)) :
    (A.constClosure * A.varWeight x * A.constClosure) (Fin.last (A.inner + 1)) j = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun k _ => by rw [constClosure_mul_varWeight_last A x k, zero_mul]

private theorem toNoncommABP_width_mid (A : GeneralNoncommABP R X) {m k : ℕ}
    (hd : 1 ≤ m + 2) (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) :
    (A.toNoncommABP (m + 2) hd).width k = A.inner := by
  dsimp only [toNoncommABP]
  have hk0 : k ≠ 0 := by omega
  have hkd : k ≠ m + 2 := by omega
  simp [hk0, hkd]

private theorem stepProd_snoc_mul_apply (A : GeneralNoncommABP R X) {k : ℕ}
    (v : Fin (k + 2) → X) (M : Matrix (Fin (A.inner + 2)) (Fin (A.inner + 2)) R)
    (hlast : ∀ j, (A.constClosure * A.varWeight (v (Fin.last (k + 1))) * M)
      (Fin.last (A.inner + 1)) j = 0)
    (j : Fin (A.inner + 2)) :
    (stepProd A (List.ofFn (Fin.snoc (Fin.init v) (v (Fin.last (k + 1))))) * M) 0 j =
      ∑ i : Fin A.inner,
        stepProd A (List.ofFn (Fin.init v)) 0 (A.midIdx i) *
          (A.constClosure * A.varWeight (v (Fin.last (k + 1))) * M) (A.midIdx i) j := by
  have hlist : List.ofFn (Fin.snoc (Fin.init v) (v (Fin.last (k + 1)))) =
      List.ofFn (Fin.init v) ++ [v (Fin.last (k + 1))] := by
    rw [List.ofFn_succ', List.concat_eq_append]
    simp [Fin.init]
  rw [hlist, stepProd_append, stepProd, stepProd, Matrix.mul_one, Matrix.mul_assoc,
    Matrix.mul_apply, sum_fin_inner_split A.inner, stepProd_col_zero A (by simp) 0,
    zero_mul, zero_add, hlast j, mul_zero, add_zero]
  rfl

private theorem coeff_pre_toNoncommABP [Fintype X] (A : GeneralNoncommABP R X) {m : ℕ}
    (hd : 1 ≤ m + 2) :
    ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) (v : Fin k → X)
      (j : Fin ((A.toNoncommABP (m + 2) hd).width k)),
      coeff (FreeMonoid.ofFn v) ((A.toNoncommABP (m + 2) hd).pre k j) =
        stepProd A (List.ofFn v) 0
          (A.midIdx (Fin.cast (toNoncommABP_width_mid A hd hk1 hkm) j)) := by
  let L := A.toNoncommABP (m + 2) hd
  intro k
  induction k with
  | zero => exact fun hk1 => absurd hk1 (by omega)
  | succ k ih =>
    intro hk1 hkm v j
    have hv : v = Fin.snoc (Fin.init v) (v (Fin.last k)) := (Fin.snoc_init_self v).symm
    rw [hv, FreeMonoid.ofFn_snoc, NoncommABP.coeff_pre_succ]
    cases k with
    | zero =>
      rw [sum_fin_of_eq_one L.width_zero, FreeMonoid.ofFn_zero, L.pre_zero, coeff_one,
        Finsupp.single_eq_same, one_mul]
      have hlist : List.ofFn (Fin.snoc (Fin.init v) (v (Fin.last 0))) = [v 0] := by
        simp [List.ofFn_succ, Fin.snoc]
      rw [hlist, stepProd, stepProd, Matrix.mul_one]
      dsimp only [L, toNoncommABP]
      simp only [↓reduceDIte]
      rfl
    | succ k' =>
      have hk'lt : k' + 1 < m + 1 := by omega
      have hstep := stepProd_snoc_mul_apply A v 1
        (by simpa [Matrix.mul_one] using constClosure_mul_varWeight_last A (v (Fin.last (k' + 1))))
        (A.midIdx (Fin.cast (toNoncommABP_width_mid A hd hk1 hkm) j))
      rw [Matrix.mul_one] at hstep
      rw [hstep]
      let e : Fin (L.width (k' + 1)) ≃ Fin A.inner :=
        (Fin.castOrderIso (toNoncommABP_width_mid A hd (Nat.succ_pos k') (by omega))).toEquiv
      refine Fintype.sum_equiv e _ _ fun i => ?_
      rw [ih (Nat.succ_pos k') (by omega) (Fin.init v) i, Matrix.mul_one]
      congr 1
      dsimp only [L, toNoncommABP]
      have hne0 : k' + 1 ≠ 0 := Nat.succ_ne_zero k'
      have hnem : k' + 1 ≠ m + 1 := by omega
      simp only [hne0, hnem, hk'lt, ↓reduceDIte]
      rfl

/-- Homogenization correctness: for `d ≥ 1`, `A.toNoncommABP d hd` preserves every degree-`d`
monomial coefficient of `A.polynomial`. -/
theorem coeff_polynomial_toNoncommABP [Fintype X] (A : GeneralNoncommABP R X) {d : ℕ}
    (hd : 1 ≤ d) (w : FreeMonoid X) (hw : w.toList.length = d) :
    coeff w (A.toNoncommABP d hd).polynomial = coeff w A.polynomial := by
  obtain ⟨u, rfl⟩ := FreeMonoid.exists_ofFn_eq w hw
  have hA : coeff (FreeMonoid.ofFn u) A.polynomial =
      (stepProd A (List.ofFn u) * A.constClosure) 0 (Fin.last (A.inner + 1)) := by
    have h := congrFun (congrFun (coeff_pathSum_eq_stepProd A (List.ofFn u)) 0)
      (Fin.last (A.inner + 1))
    simpa [polynomial, FreeMonoid.ofFn] using h
  rw [hA]
  cases d with
  | zero => exact absurd hd (by omega)
  | succ d =>
    cases d with
    | zero =>
      -- Degree 1: single edge weight equals `constClosure * varWeight (u 0) * constClosure`
      let L := A.toNoncommABP 1 hd
      have hu : FreeMonoid.ofFn u = FreeMonoid.ofFn (fun _ : Fin 0 => u 0) * FreeMonoid.of (u 0) :=
        by
        rw [← FreeMonoid.ofFn_snoc]
        congr 1
        ext i
        fin_cases i
        rfl
      have hL : coeff (FreeMonoid.ofFn u) L.polynomial =
          (A.constClosure * A.varWeight (u 0) * A.constClosure) 0 (Fin.last (A.inner + 1)) := by
        rw [NoncommABP.polynomial, map_sum, sum_fin_of_eq_one (rfl : L.width 1 = 1), hu,
          NoncommABP.coeff_pre_succ, sum_fin_of_eq_one (rfl : L.width 0 = 1),
          FreeMonoid.ofFn_zero, L.pre_zero, coeff_one, Finsupp.single_eq_same, one_mul]
        rfl
      rw [hL]
      simp [List.ofFn_succ, stepProd]
    | succ m =>
      -- Degree `m + 2`: combine prefix coefficients from `coeff_pre_toNoncommABP` with final layer
      let L := A.toNoncommABP (m + 2) hd
      have hu : u = Fin.snoc (Fin.init u) (u (Fin.last (m + 1))) := (Fin.snoc_init_self u).symm
      rw [hu, NoncommABP.polynomial, map_sum,
        stepProd_snoc_mul_apply A u A.constClosure
          (constClosure_mul_varWeight_mul_constClosure_last A (u (Fin.last (m + 1)))),
        sum_fin_of_eq_one L.width_deg, FreeMonoid.ofFn_snoc, NoncommABP.coeff_pre_succ]
      let e : Fin (L.width (m + 1)) ≃ Fin A.inner :=
        (Fin.castOrderIso (toNoncommABP_width_mid A hd (Nat.succ_pos m) le_rfl)).toEquiv
      refine Fintype.sum_equiv e _ _ fun i => ?_
      rw [coeff_pre_toNoncommABP A hd (m + 1) (Nat.succ_pos m) le_rfl (Fin.init u) i]
      congr 1
      dsimp only [L, toNoncommABP]
      simp only [Nat.succ_ne_zero m, ↓reduceDIte]
      rfl

private theorem coeff_polynomial_one [Fintype X] (A : GeneralNoncommABP R X) :
    coeff (1 : FreeMonoid X) A.polynomial = A.constClosure 0 (Fin.last (A.inner + 1)) := by
  have h := congrFun (congrFun (A.coeff_pathSum_eq_stepProd []) 0) (Fin.last (A.inner + 1))
  simpa [polynomial, stepProd] using h

private theorem coeff_mul_eq_zero_of_length_gt {S : Type*} [CommRing S]
    {a b : FreeAlgebra S X} {ra rb : ℕ}
    (ha : ∀ u : FreeMonoid X, ra < u.toList.length → coeff u a = 0)
    (hb : ∀ v : FreeMonoid X, rb < v.toList.length → coeff v b = 0)
    {w : FreeMonoid X} (hw : ra + rb < w.toList.length) :
    coeff w (a * b) = 0 := by
  rw [FreeAlgebra.coeff_mul]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi_le : i ≤ w.toList.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  by_cases hleft : ra < i
  · have hlen1 : ra < ({ toList := List.take i w.toList } : FreeMonoid X).toList.length := by
      simpa [List.length_take, Nat.min_eq_left hi_le] using hleft
    rw [ha _ hlen1, zero_mul]
  · have hlen2 : rb < ({ toList := List.drop i w.toList } : FreeMonoid X).toList.length := by
      simp only [List.length_drop]
      omega
    rw [hb _ hlen2, mul_zero]

private theorem coeff_pow_edgeMatrix_eq_zero_of_gt {S : Type*} [CommRing S] [Fintype X]
    (A : GeneralNoncommABP S X) (r : ℕ) (i j : Fin (A.inner + 2))
    (w : FreeMonoid X) (hw : r < w.toList.length) :
    coeff w ((A.edgeMatrix ^ r) i j) = 0 := by
  induction r generalizing i j w with
  | zero =>
    have hw1 : (1 : FreeMonoid X) ≠ w := fun h => by simp [← h] at hw
    by_cases hij : i = j
    · subst hij
      rw [pow_zero, Matrix.one_apply_eq]
      simp [FreeAlgebra.coeff_one, hw1]
    · simp [Matrix.one_apply_ne hij]
  | succ r ih =>
    rw [pow_succ, Matrix.mul_apply, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    refine coeff_mul_eq_zero_of_length_gt (ra := r) (rb := 1) (ih i k) (fun v hv => ?_) hw
    rw [GeneralNoncommABP.edgeMatrix.eq_1, Matrix.of_apply, GeneralNoncommABP.edge.eq_1,
      map_add, map_sum]
    simp only [map_smul, FreeAlgebra.coeff_algebraMap, FreeAlgebra.coeff_ι, smul_eq_mul]
    have hv1 : (1 : FreeMonoid X) ≠ v := fun h => by simp [← h] at hv
    have hconst0 : (Finsupp.single (1 : FreeMonoid X) (A.constWeight k j)) v = 0 :=
      Finsupp.single_eq_of_ne hv1.symm
    have hlin0 : ∑ x : X, A.varWeight x k j * (Finsupp.single (FreeMonoid.of x) (1 : S)) v = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [Finsupp.single_eq_of_ne (freeMonoid_ne_of_length_ne (by simp; omega)).symm, mul_zero]
    rw [hconst0, hlin0, add_zero]

private theorem coeff_polynomial_eq_zero_of_gt {S : Type*} [CommRing S] [Fintype X]
    (A : GeneralNoncommABP S X) {w : FreeMonoid X} (hw : A.inner + 1 < w.toList.length) :
    coeff w A.polynomial = 0 := by
  rw [GeneralNoncommABP.polynomial, GeneralNoncommABP.pathSum, Matrix.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun r hr => ?_
  have hr_le : r ≤ A.inner + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  exact coeff_pow_edgeMatrix_eq_zero_of_gt A r 0 (Fin.last (A.inner + 1)) w (by omega)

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
    · have hw1 : w = 1 :=
        (FreeMonoid.ofList_toList w).symm.trans
          (congrArg FreeMonoid.ofList (List.length_eq_zero_iff.mp hw0))
      rw [hw1, coeff_polynomial_one, hc0]
    · by_cases hwle : w.toList.length ≤ A.inner + 1
      · have hm : w.toList.length - 1 < A.inner + 1 := by omega
        rw [← A.coeff_polynomial_toNoncommABP (d := w.toList.length - 1 + 1)
          (Nat.succ_pos _) w (by omega), hdeg _ hm, map_zero]
      · exact coeff_polynomial_eq_zero_of_gt A (by omega)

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
