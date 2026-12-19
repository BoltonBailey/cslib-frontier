/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Matrix.Mul

/-!
# Core definitions and semantics of `LayeredVarABP`

Defines ring-independent layered variable algebraic branching programs
(`Cslib.BranchingPrograms.LayeredVarABP`), canonical source/sink vertices, structural measures
(`width`, `vertexCount`, `edgeCount`), weighted matrix-product semantics over any semiring
(`stepMatrixAt`, `prefixVecAt`, `layerProdAt`, `evalAt`), and universal polynomial semantics in
`MvPolynomial σ R` (`stepMatrix`, `prefixVec`, `layerProd`, `eval`) with base-change and
specialization laws (`eval_map`, `aeval_eval`, `aeval_eval_eq_layerProdAt`, `eval_eval`).
-/

public section

namespace Cslib.BranchingPrograms

universe u v w

/-- A ring-independent layered directed graph algebraic branching program with `Option σ` edge
labels (at most one edge between consecutive-layer vertices; `none` denotes an absent edge of
weight `0`, and `some x` denotes an edge labelled by `x : σ`). -/
structure LayeredVarABP (σ : Type u) where
  /-- Number of edge layers (equal to the homogeneous degree of the computed polynomial). -/
  length : ℕ
  /-- Number of vertices in each layer `0, …, length`. -/
  layerSize : Fin (length + 1) → ℕ
  /-- Layer `0` has a single source vertex. -/
  sourceUnit : layerSize ⟨0, Nat.zero_lt_succ length⟩ = 1
  /-- Layer `length` has a single sink vertex. -/
  sinkUnit : layerSize ⟨length, Nat.lt_succ_self length⟩ = 1
  /-- Edge label from vertex `u` in layer `k` to vertex `v` in layer `k + 1`. -/
  edgeLabel : (k : Fin length) →
    Fin (layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) →
    Fin (layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) → Option σ

namespace LayeredVarABP

variable {σ : Type u}

/-! ### Canonical source and sink vertices -/

/-- The unique source vertex in layer `0`. -/
@[expose]
def source (A : LayeredVarABP σ) : Fin (A.layerSize ⟨0, Nat.zero_lt_succ A.length⟩) :=
  ⟨0, A.sourceUnit.symm ▸ Nat.zero_lt_one⟩

/-- The unique sink vertex in layer `A.length`. -/
@[expose]
def sink (A : LayeredVarABP σ) : Fin (A.layerSize ⟨A.length, Nat.lt_succ_self A.length⟩) :=
  ⟨0, A.sinkUnit.symm ▸ Nat.zero_lt_one⟩

/-- The index of `A.source` is `0`. -/
@[simp]
theorem source_val (A : LayeredVarABP σ) : A.source.val = 0 := by rfl

/-- The index of `A.sink` is `0`. -/
@[simp]
theorem sink_val (A : LayeredVarABP σ) : A.sink.val = 0 := by rfl

/-- Every vertex in layer `0` equals `A.source`. -/
theorem eq_source (A : LayeredVarABP σ)
    (u : Fin (A.layerSize ⟨0, Nat.zero_lt_succ A.length⟩)) : u = A.source :=
  Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq u.isLt A.sourceUnit))

/-- Every vertex in layer `A.length` equals `A.sink`. -/
theorem eq_sink (A : LayeredVarABP σ)
    (v : Fin (A.layerSize ⟨A.length, Nat.lt_succ_self A.length⟩)) : v = A.sink :=
  Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq v.isLt A.sinkUnit))

theorem sum_sourceLayer {M : Type*} [AddCommMonoid M] (A : LayeredVarABP σ)
    (f : Fin (A.layerSize ⟨0, Nat.zero_lt_succ A.length⟩) → M) :
    (∑ u, f u) = f A.source :=
  Finset.sum_eq_single A.source (fun u _ hu => absurd (A.eq_source u) hu)
    (fun h => absurd (Finset.mem_univ A.source) h)

@[simp]
theorem sum_sinkLayer {M : Type*} [AddCommMonoid M] (A : LayeredVarABP σ)
    (f : Fin (A.layerSize ⟨A.length, Nat.lt_succ_self A.length⟩) → M) :
    (∑ v, f v) = f A.sink :=
  Finset.sum_eq_single A.sink (fun v _ hv => absurd (A.eq_sink v) hv)
    (fun h => absurd (Finset.mem_univ A.sink) h)

/-- Congruence for `LayeredVarABP.edgeLabel` across proof-irrelevant `Fin` index equalities. -/
theorem edgeLabel_congr (A : LayeredVarABP σ) {k₁ k₂ : Fin A.length} (hk : k₁ = k₂)
    {u₁ : Fin (A.layerSize ⟨k₁.val, Nat.lt_succ_of_lt k₁.isLt⟩)}
    {u₂ : Fin (A.layerSize ⟨k₂.val, Nat.lt_succ_of_lt k₂.isLt⟩)}
    {v₁ : Fin (A.layerSize ⟨k₁.val + 1, Nat.succ_lt_succ k₁.isLt⟩)}
    {v₂ : Fin (A.layerSize ⟨k₂.val + 1, Nat.succ_lt_succ k₂.isLt⟩)}
    (hu : u₁.val = u₂.val) (hv : v₁.val = v₂.val) :
    A.edgeLabel k₁ u₁ v₁ = A.edgeLabel k₂ u₂ v₂ := by
  subst hk
  rw [Fin.ext hu, Fin.ext hv]

/-! ### Structural measures -/

/-- The width of `A`: the maximum layer size across all `A.length + 1` layers. -/
def width (A : LayeredVarABP σ) : ℕ :=
  Finset.univ.sup A.layerSize

/-- Defining equation for `width`. -/
theorem width_eq (A : LayeredVarABP σ) : A.width = Finset.univ.sup A.layerSize := by rfl

/-- Every layer size is at most `A.width`. -/
theorem layerSize_le_width (A : LayeredVarABP σ) (k : Fin (A.length + 1)) :
    A.layerSize k ≤ A.width :=
  Finset.le_sup (f := A.layerSize) (Finset.mem_univ k)

/-- `A.width ≤ w` iff every layer has at most `w` vertices. -/
theorem width_le_iff (A : LayeredVarABP σ) {w : ℕ} :
    A.width ≤ w ↔ ∀ k : Fin (A.length + 1), A.layerSize k ≤ w := by
  simp only [width, Finset.sup_le_iff, Finset.mem_univ, true_implies]

/-- Every `LayeredVarABP` has width at least `1` (from its source layer). -/
theorem one_le_width (A : LayeredVarABP σ) : 1 ≤ A.width :=
  A.sourceUnit.symm.trans_le (A.layerSize_le_width ⟨0, Nat.zero_lt_succ A.length⟩)

/-- Every `LayeredVarABP` has positive width. -/
theorem width_pos (A : LayeredVarABP σ) : 0 < A.width :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one A.one_le_width

instance instNeZeroWidth (A : LayeredVarABP σ) : NeZero A.width :=
  ⟨Nat.ne_of_gt A.width_pos⟩

/-- Total number of vertices across all `A.length + 1` layers. -/
def vertexCount (A : LayeredVarABP σ) : ℕ :=
  ∑ k : Fin (A.length + 1), A.layerSize k

/-- Defining equation for `vertexCount`. -/
theorem vertexCount_eq (A : LayeredVarABP σ) :
    A.vertexCount = ∑ k : Fin (A.length + 1), A.layerSize k := by rfl

/-- Every `LayeredVarABP` has at least one vertex. -/
theorem one_le_vertexCount (A : LayeredVarABP σ) : 1 ≤ A.vertexCount :=
  A.sourceUnit.symm.trans_le <|
    Finset.single_le_sum (f := A.layerSize) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (⟨0, Nat.zero_lt_succ A.length⟩ : Fin (A.length + 1)))

/-- Upper bound `A.vertexCount ≤ (A.length + 1) * A.width`. -/
theorem vertexCount_le (A : LayeredVarABP σ) :
    A.vertexCount ≤ (A.length + 1) * A.width := by
  calc A.vertexCount
      ≤ ∑ _k : Fin (A.length + 1), A.width :=
        Finset.sum_le_sum fun k _ => A.layerSize_le_width k
    _ = (A.length + 1) * A.width := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Total number of present (`isSome`) edges across all layers of `A`. -/
def edgeCount (A : LayeredVarABP σ) : ℕ :=
  ∑ k : Fin A.length,
    ∑ u : Fin (A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩),
      ∑ v : Fin (A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩),
        if (A.edgeLabel k u v).isSome then 1 else 0

/-- Defining equation for `edgeCount`. -/
theorem edgeCount_eq (A : LayeredVarABP σ) :
    A.edgeCount =
      ∑ k : Fin A.length,
        ∑ u : Fin (A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩),
          ∑ v : Fin (A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩),
            if (A.edgeLabel k u v).isSome then 1 else 0 := by rfl

/-- Exact bipartite upper bound on `edgeCount` from consecutive layer sizes. -/
theorem edgeCount_le_sum_mul (A : LayeredVarABP σ) :
    A.edgeCount ≤
      ∑ k : Fin A.length,
        A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *
          A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ := by
  refine Finset.sum_le_sum fun k _ => ?_
  calc ∑ u, ∑ v, (if (A.edgeLabel k u v).isSome then 1 else 0)
      ≤ ∑ _u : Fin (A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩),
          ∑ _v : Fin (A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩), 1 :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- Width-squared upper bound `A.edgeCount ≤ A.length * A.width ^ 2`. -/
theorem edgeCount_le_length_mul_width_sq (A : LayeredVarABP σ) :
    A.edgeCount ≤ A.length * A.width ^ 2 :=
  A.edgeCount_le_sum_mul.trans <|
    (Finset.sum_le_sum fun _ _ =>
      Nat.mul_le_mul (A.layerSize_le_width _) (A.layerSize_le_width _)).trans_eq <| by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, sq]

/-! ### Weighted matrix-product semantics over any semiring -/

section WeightedEval

variable {S : Type v} [Semiring S]

/-- Weighted transition matrix of layer `k` under edge-weight assignment `w : σ → S`. -/
def stepMatrixAt (w : σ → S) (A : LayeredVarABP σ) (k : Fin A.length) :
    Matrix (Fin (A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩))
      (Fin (A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)) S :=
  Matrix.of fun u v => Option.elim (A.edgeLabel k u v) 0 w

@[simp]
theorem stepMatrixAt_apply (w : σ → S) (A : LayeredVarABP σ) (k : Fin A.length)
    (u : Fin (A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩))
    (v : Fin (A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)) :
    A.stepMatrixAt w k u v = Option.elim (A.edgeLabel k u v) 0 w := by rfl

/-- Prefix path-weight vector at layer `j ≤ A.length` under weights `w : σ → S`. -/
def prefixVecAt (w : σ → S) (A : LayeredVarABP σ) :
    (j : ℕ) → (hj : j ≤ A.length) → Fin (A.layerSize ⟨j, Nat.lt_succ_of_le hj⟩) → S
  | 0, _, _ => 1
  | j + 1, hj, v =>
      ∑ u : Fin (A.layerSize ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩),
        prefixVecAt w A j (Nat.le_of_succ_le hj) u *
          Option.elim (A.edgeLabel ⟨j, hj⟩ u v) 0 w

@[simp]
theorem prefixVecAt_zero (w : σ → S) (A : LayeredVarABP σ)
    (u : Fin (A.layerSize ⟨0, Nat.zero_lt_succ A.length⟩)) :
    A.prefixVecAt w 0 (Nat.zero_le A.length) u = 1 := by rfl

@[simp]
theorem prefixVecAt_succ (w : σ → S) (A : LayeredVarABP σ) {j : ℕ} (hj : j + 1 ≤ A.length)
    (v : Fin (A.layerSize ⟨j + 1, Nat.lt_succ_of_le hj⟩)) :
    A.prefixVecAt w (j + 1) hj v =
      ∑ u : Fin (A.layerSize ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩),
        A.prefixVecAt w j (Nat.le_of_succ_le hj) u *
          Option.elim (A.edgeLabel ⟨j, hj⟩ u v) 0 w := by rfl

/-- One step of `prefixVecAt` is row-vector times `stepMatrixAt`. -/
theorem prefixVecAt_succ_eq_vecMul (w : σ → S) (A : LayeredVarABP σ) {j : ℕ}
    (hj : j + 1 ≤ A.length) :
    A.prefixVecAt w (j + 1) hj =
      Matrix.vecMul (A.prefixVecAt w j (Nat.le_of_succ_le hj))
        (A.stepMatrixAt w ⟨j, hj⟩) := by
  funext v
  simp only [prefixVecAt_succ, Matrix.vecMul, dotProduct, stepMatrixAt_apply]

/-- Product of transition matrices from layer `0` to layer `j ≤ A.length`. -/
def layerProdAt (w : σ → S) (A : LayeredVarABP σ) :
    (j : ℕ) → (hj : j ≤ A.length) →
    Matrix (Fin (A.layerSize ⟨0, Nat.zero_lt_succ A.length⟩))
      (Fin (A.layerSize ⟨j, Nat.lt_succ_of_le hj⟩)) S
  | 0, _ => 1
  | j + 1, hj => layerProdAt w A j (Nat.le_of_succ_le hj) * A.stepMatrixAt w ⟨j, hj⟩

@[simp]
theorem layerProdAt_zero (w : σ → S) (A : LayeredVarABP σ) :
    A.layerProdAt w 0 (Nat.zero_le A.length) = 1 := by rfl

@[simp]
theorem layerProdAt_succ (w : σ → S) (A : LayeredVarABP σ) {j : ℕ} (hj : j + 1 ≤ A.length) :
    A.layerProdAt w (j + 1) hj =
      A.layerProdAt w j (Nat.le_of_succ_le hj) * A.stepMatrixAt w ⟨j, hj⟩ := by rfl

/-- The source row of `layerProdAt` coincides with `prefixVecAt`. -/
theorem layerProdAt_source_eq_prefixVecAt (w : σ → S) (A : LayeredVarABP σ) :
    ∀ (j : ℕ) (hj : j ≤ A.length) (v : Fin (A.layerSize ⟨j, Nat.lt_succ_of_le hj⟩)),
      A.layerProdAt w j hj A.source v = A.prefixVecAt w j hj v
  | 0, _, v => by
      simp only [layerProdAt_zero, Matrix.one_apply, (A.eq_source v).symm, ite_true,
        prefixVecAt_zero]
  | j + 1, hj, v => by
      simp only [layerProdAt_succ, Matrix.mul_apply, stepMatrixAt_apply, prefixVecAt_succ,
        layerProdAt_source_eq_prefixVecAt w A j (Nat.le_of_succ_le hj)]

/-- Scalar evaluation of `A` at edge weights `w : σ → S`. -/
def evalAt (w : σ → S) (A : LayeredVarABP σ) : S :=
  A.prefixVecAt w A.length le_rfl A.sink

/-- Defining equation for `evalAt` via `prefixVecAt`. -/
theorem evalAt_eq_prefixVecAt (w : σ → S) (A : LayeredVarABP σ) :
    A.evalAt w = A.prefixVecAt w A.length le_rfl A.sink := by rfl

/-- `evalAt` is the `(source, sink)` entry of the full layer matrix product `layerProdAt`. -/
theorem evalAt_eq_layerProdAt (w : σ → S) (A : LayeredVarABP σ) :
    A.evalAt w = A.layerProdAt w A.length le_rfl A.source A.sink :=
  (A.layerProdAt_source_eq_prefixVecAt w A.length le_rfl A.sink).symm

/-- Every length-`0` layered ABP evaluates to `1` (the single empty path). -/
theorem evalAt_of_length_zero (w : σ → S) (A : LayeredVarABP σ) (h0 : A.length = 0) :
    A.evalAt w = 1 := by
  rcases A with ⟨length, _, _, _, _⟩
  dsimp only at h0
  subst h0
  rfl

/-- Every length-`1` layered ABP evaluates to its unique source-to-sink edge weight. -/
theorem evalAt_of_length_one (w : σ → S) (A : LayeredVarABP σ) (h1 : A.length = 1) :
    A.evalAt w =
      Option.elim
        (A.edgeLabel ⟨0, h1.symm ▸ Nat.zero_lt_one⟩ A.source
          (A.sink.cast (congrArg A.layerSize (Fin.ext h1)))) 0 w := by
  rcases A with ⟨length, layerSize, sourceUnit, sinkUnit, edgeLabel⟩
  dsimp only at h1
  subst h1
  simp only [evalAt_eq_prefixVecAt, prefixVecAt_succ, prefixVecAt_zero, one_mul, Fin.cast_refl]
  exact sum_sourceLayer ⟨1, layerSize, sourceUnit, sinkUnit, edgeLabel⟩ _

/-- Over an empty variable type `σ`, every ABP of positive length evaluates to `0`. -/
theorem evalAt_eq_zero_of_isEmpty [IsEmpty σ] (w : σ → S) (A : LayeredVarABP σ)
    (hpos : 1 ≤ A.length) : A.evalAt w = 0 := by
  rcases A with ⟨_ | L, _, _, _, edgeLabel⟩
  · exact absurd hpos (Nat.not_succ_le_zero 0)
  · simp only [evalAt_eq_prefixVecAt, prefixVecAt_succ]
    refine Finset.sum_eq_zero fun u _ => ?_
    cases edgeLabel ⟨L, Nat.lt_succ_self L⟩ u _ with
    | none => simp only [Option.elim, mul_zero]
    | some x => exact IsEmpty.elim ‹IsEmpty σ› x

/-- `stepMatrixAt` commutes with every semiring homomorphism. -/
theorem map_stepMatrixAt {T : Type w} [Semiring T] (φ : S →+* T) (w : σ → S)
    (A : LayeredVarABP σ) (k : Fin A.length) :
    (A.stepMatrixAt w k).map φ = A.stepMatrixAt (φ ∘ w) k := by
  ext u v
  cases h : A.edgeLabel k u v <;>
    simp only [Matrix.map_apply, stepMatrixAt_apply, h, Option.elim, map_zero, Function.comp_apply]

/-- `prefixVecAt` commutes with every semiring homomorphism. -/
theorem map_prefixVecAt {T : Type w} [Semiring T] (φ : S →+* T) (w : σ → S)
    (A : LayeredVarABP σ) :
    ∀ (j : ℕ) (hj : j ≤ A.length) (v : Fin (A.layerSize ⟨j, Nat.lt_succ_of_le hj⟩)),
      φ (A.prefixVecAt w j hj v) = A.prefixVecAt (φ ∘ w) j hj v
  | 0, _, _ => by simp only [prefixVecAt_zero, map_one]
  | j + 1, hj, v => by
      simp only [prefixVecAt_succ, map_sum, map_mul,
        map_prefixVecAt φ w A j (Nat.le_of_succ_le hj)]
      refine Finset.sum_congr rfl fun u _ => ?_
      cases A.edgeLabel ⟨j, hj⟩ u v <;> simp only [Option.elim, map_zero, Function.comp_apply]

/-- `layerProdAt` commutes with every semiring homomorphism. -/
theorem map_layerProdAt {T : Type w} [Semiring T] (φ : S →+* T) (w : σ → S)
    (A : LayeredVarABP σ) :
    ∀ (j : ℕ) (hj : j ≤ A.length),
      (A.layerProdAt w j hj).map φ = A.layerProdAt (φ ∘ w) j hj
  | 0, _ => by
      ext u v
      by_cases h : u = v <;>
        simp only [layerProdAt_zero, Matrix.map_apply, Matrix.one_apply, h, ite_true, ite_false,
          map_one, map_zero]
  | j + 1, hj => by
      rw [layerProdAt_succ, layerProdAt_succ, Matrix.map_mul,
        map_layerProdAt φ w A j (Nat.le_of_succ_le hj), map_stepMatrixAt]

/-- Naturality of `evalAt` under every semiring homomorphism `φ : S →+* T`. -/
theorem map_evalAt {T : Type w} [Semiring T] (φ : S →+* T) (w : σ → S) (A : LayeredVarABP σ) :
    φ (A.evalAt w) = A.evalAt (φ ∘ w) :=
  A.map_prefixVecAt φ w A.length le_rfl A.sink

end WeightedEval

/-! ### Universal polynomial semantics over any commutative semiring -/

section PolyEval

variable {R : Type v} [CommSemiring R]

/-- Polynomial transition matrix of layer `k` over `MvPolynomial σ R`. -/
noncomputable def stepMatrix (A : LayeredVarABP σ) (k : Fin A.length) :
    Matrix (Fin (A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩))
      (Fin (A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)) (MvPolynomial σ R) :=
  A.stepMatrixAt (MvPolynomial.X (R := R)) k

@[simp]
theorem stepMatrix_apply (A : LayeredVarABP σ) (k : Fin A.length)
    (u : Fin (A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩))
    (v : Fin (A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)) :
    A.stepMatrix (R := R) k u v = Option.elim (A.edgeLabel k u v) 0 MvPolynomial.X := by rfl

/-- Prefix polynomial vector at layer `j ≤ A.length` in `MvPolynomial σ R`. -/
noncomputable def prefixVec (A : LayeredVarABP σ) (j : ℕ) (hj : j ≤ A.length) :
    Fin (A.layerSize ⟨j, Nat.lt_succ_of_le hj⟩) → MvPolynomial σ R :=
  A.prefixVecAt (MvPolynomial.X (R := R)) j hj

@[simp]
theorem prefixVec_zero (A : LayeredVarABP σ)
    (u : Fin (A.layerSize ⟨0, Nat.zero_lt_succ A.length⟩)) :
    A.prefixVec (R := R) 0 (Nat.zero_le A.length) u = 1 := by rfl

@[simp]
theorem prefixVec_succ (A : LayeredVarABP σ) {j : ℕ} (hj : j + 1 ≤ A.length)
    (v : Fin (A.layerSize ⟨j + 1, Nat.lt_succ_of_le hj⟩)) :
    A.prefixVec (R := R) (j + 1) hj v =
      ∑ u : Fin (A.layerSize ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩),
        A.prefixVec (R := R) j (Nat.le_of_succ_le hj) u *
          Option.elim (A.edgeLabel ⟨j, hj⟩ u v) 0 MvPolynomial.X := by rfl

/-- Matrix product of polynomial transition matrices from layer `0` to layer `j`. -/
noncomputable def layerProd (A : LayeredVarABP σ) (j : ℕ) (hj : j ≤ A.length) :
    Matrix (Fin (A.layerSize ⟨0, Nat.zero_lt_succ A.length⟩))
      (Fin (A.layerSize ⟨j, Nat.lt_succ_of_le hj⟩)) (MvPolynomial σ R) :=
  A.layerProdAt (MvPolynomial.X (R := R)) j hj

@[simp]
theorem layerProd_zero (A : LayeredVarABP σ) :
    A.layerProd (R := R) 0 (Nat.zero_le A.length) = 1 := by rfl

@[simp]
theorem layerProd_succ (A : LayeredVarABP σ) {j : ℕ} (hj : j + 1 ≤ A.length) :
    A.layerProd (R := R) (j + 1) hj =
      A.layerProd (R := R) j (Nat.le_of_succ_le hj) * A.stepMatrix (R := R) ⟨j, hj⟩ := by rfl

/-- The source row of `layerProd` equals `prefixVec`. -/
theorem layerProd_source_eq_prefixVec (A : LayeredVarABP σ) (j : ℕ) (hj : j ≤ A.length)
    (v : Fin (A.layerSize ⟨j, Nat.lt_succ_of_le hj⟩)) :
    A.layerProd (R := R) j hj A.source v = A.prefixVec (R := R) j hj v :=
  A.layerProdAt_source_eq_prefixVecAt MvPolynomial.X j hj v

/-- The multivariate polynomial in `MvPolynomial σ R` computed by `A`. -/
noncomputable def eval (A : LayeredVarABP σ) : MvPolynomial σ R :=
  A.evalAt (MvPolynomial.X (R := R))

/-- `A.eval` is `A.evalAt MvPolynomial.X`. -/
theorem eval_eq_evalAt (A : LayeredVarABP σ) :
    A.eval (R := R) = A.evalAt (MvPolynomial.X (R := R)) := by rfl

/-- `A.eval` is the `(source, sink)` entry of `A.layerProd`. -/
theorem eval_eq_layerProd (A : LayeredVarABP σ) :
    A.eval (R := R) = A.layerProd (R := R) A.length le_rfl A.source A.sink :=
  A.evalAt_eq_layerProdAt (MvPolynomial.X (R := R))

/-- Every length-`0` layered ABP computes the constant polynomial `1`. -/
theorem eval_of_length_zero (A : LayeredVarABP σ) (h0 : A.length = 0) :
    A.eval (R := R) = 1 :=
  A.evalAt_of_length_zero MvPolynomial.X h0

/-- Every length-`1` layered ABP computes `0` or a single variable `X x`. -/
theorem eval_of_length_one (A : LayeredVarABP σ) (h1 : A.length = 1) :
    A.eval (R := R) =
      Option.elim
        (A.edgeLabel ⟨0, h1.symm ▸ Nat.zero_lt_one⟩ A.source
          (A.sink.cast (congrArg A.layerSize (Fin.ext h1))))
        0 MvPolynomial.X :=
  A.evalAt_of_length_one MvPolynomial.X h1

/-- Over an empty variable type `σ`, every ABP of positive length computes `0`. -/
theorem eval_eq_zero_of_isEmpty [IsEmpty σ] (A : LayeredVarABP σ) (hpos : 1 ≤ A.length) :
    A.eval (R := R) = 0 :=
  A.evalAt_eq_zero_of_isEmpty MvPolynomial.X hpos

/-- Universal base-change law: `A.eval` commutes with every ring homomorphism `φ : R →+* S`. -/
theorem eval_map {S : Type w} [CommSemiring S] (φ : R →+* S) (A : LayeredVarABP σ) :
    MvPolynomial.map φ (A.eval (R := R)) = A.eval (R := S) := by
  simpa only [eval_eq_evalAt, Function.comp_def, MvPolynomial.map_X] using
    A.map_evalAt (MvPolynomial.map φ) (MvPolynomial.X (R := R))

/-- Specialization law: evaluating `A.eval` in an `R`-algebra `S` at `v : σ → S` equals
`A.evalAt v`. -/
theorem aeval_eval {S : Type w} [CommSemiring S] [Algebra R S] (v : σ → S)
    (A : LayeredVarABP σ) :
    MvPolynomial.aeval v (A.eval (R := R)) = A.evalAt v := by
  simpa only [eval_eq_evalAt, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_def,
    MvPolynomial.aeval_X] using
    A.map_evalAt (MvPolynomial.aeval v).toRingHom (MvPolynomial.X (R := R))

/-- Matrix-product specialization law: `MvPolynomial.aeval v A.eval` equals the `(source, sink)`
entry of the scalar matrix product `A.layerProdAt v`. -/
theorem aeval_eval_eq_layerProdAt {S : Type w} [CommSemiring S] [Algebra R S] (v : σ → S)
    (A : LayeredVarABP σ) :
    MvPolynomial.aeval v (A.eval (R := R)) =
      A.layerProdAt v A.length le_rfl A.source A.sink :=
  (A.aeval_eval v).trans (A.evalAt_eq_layerProdAt v)

/-- Ring evaluation law: `MvPolynomial.eval v A.eval = A.evalAt v`. -/
theorem eval_eval (v : σ → R) (A : LayeredVarABP σ) :
    MvPolynomial.eval v (A.eval (R := R)) = A.evalAt v := by
  simpa only [eval_eq_evalAt, Function.comp_def, MvPolynomial.eval_X] using
    A.map_evalAt (MvPolynomial.eval v) (MvPolynomial.X (R := R))

end PolyEval

end LayeredVarABP

end Cslib.BranchingPrograms
