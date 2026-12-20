/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.NoncommutativeGrothendieck.MatrixSpectral
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerNorm
import CslibFrontier.Tactic.SumRing

/-!
# Completely Bounded Norms on Complex Matrix Algebras

This module develops completely bounded norms for linear maps and bilinear forms on
finite-dimensional complex matrix C*-algebras `Matrix m m ℂ` and `Matrix n n ℂ` (equipped with
the `ℓ²` operator norm), establishing the completely positive identity at `1`, Tomiyama's exact
evaluation of the completely bounded norm of the transpose map, and Christensen–Sinclair
completely bounded dominance for sandwiched bilinear forms.

## Main definitions

* `Cslib.Analysis.Grothendieck.matrixAmplify`: `k`-th matrix amplification
  `Id_{M_k} ⊗ Φ : M_k(M_m) →ₗ[ℂ] M_k(M_n)` of a linear map `Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ`.
* `Cslib.Analysis.Grothendieck.cbNorm`: completely bounded norm
  `‖Φ‖_{cb} = ⨆ k, ‖matrixAmplify (k + 1) Φ‖` [Paulsen2002].
* `Cslib.Analysis.Grothendieck.krausMap`: elementary / Kraus operator `X ↦ ∑ t, V t * X * (W t)ᴴ`.
* `Cslib.Analysis.Grothendieck.bilinAmplify`, `Cslib.Analysis.Grothendieck.bilinCBNorm`:
  matrix-product amplification and Christensen–Sinclair completely bounded norm of a bilinear form
  `B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ` [ChristensenSinclair1987].
* `Cslib.Analysis.Grothendieck.sandwichedBilin`: sandwiched bilinear form
  `(X, Y) ↦ star ξ ⬝ᵥ ((X * M * Y) *ᵥ η)`.
* `Cslib.Analysis.Grothendieck.traceBilin`: trace pairing `(X, Y) ↦ (X * Y).trace` on
  `Matrix m m ℂ`.

## Main results

* `Cslib.Analysis.Grothendieck.norm_matrixAmplify_le_cbNorm`,
  `Cslib.Analysis.Grothendieck.opNorm_le_cbNorm`: every amplification and `Φ` itself are bounded
  in operator norm by `cbNorm Φ` [Paulsen2002].
* `Cslib.Analysis.Grothendieck.norm_matrixAmplify_kraus_le`,
  `Cslib.Analysis.Grothendieck.cbNorm_kraus_le`,
  `Cslib.Analysis.Grothendieck.cbNorm_kraus_self_eq_norm_one`: uniform amplification bound for
  Kraus operators and `cbNorm (krausMap V V) = ‖krausMap V V 1‖` for completely positive Kraus
  maps [Paulsen2002].
* `Cslib.Analysis.Grothendieck.opNorm_transpose`,
  `Cslib.Analysis.Grothendieck.cbNorm_transpose`: Tomiyama's evaluation
  `‖transpose‖ = 1` (for nonempty `m`) versus `cbNorm transpose = Fintype.card m`, strictly
  separating `cbNorm` from the operator norm for `Fintype.card m ≥ 2` [Tomiyama1983].
* `Cslib.Analysis.Grothendieck.bilinOpNorm_le_bilinCBNorm`,
  `Cslib.Analysis.Grothendieck.norm_bilinAmplify_sandwiched_le`,
  `Cslib.Analysis.Grothendieck.bilinCBNorm_sandwiched_le`: Christensen–Sinclair completely bounded
  dominance for sandwiched bilinear forms [ChristensenSinclair1987].
* `Cslib.Analysis.Grothendieck.bilinOpNorm_traceBilin`,
  `Cslib.Analysis.Grothendieck.bilinCBNorm_traceBilin`: exact evaluations
  `bilinOpNorm (traceBilin m) = Fintype.card m` and `bilinCBNorm (traceBilin m) = Fintype.card m`.

## References

* [E. Christensen and A. M. Sinclair, *Representations of completely bounded multilinear
  operators*][ChristensenSinclair1987] (locator not verified against primary text).
* [V. I. Paulsen, *Completely Bounded Maps and Operator Algebras*][Paulsen2002] (locator not
  verified against primary text).
* [J. Tomiyama, *On the transpose map of matrix algebras*][Tomiyama1983] (locator not verified
  against primary text).
-/

public section

namespace Cslib.Analysis.Grothendieck

open Finset Matrix
open Cslib.ForMathlib.Matrix (l2_opNorm_one_kronecker_le)
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

/-! ### Block extraction and Kronecker operator-norm helpers -/

section BlockHelpers

private def matSlice {k l m n : Type*} (Z : Matrix (k × m) (l × n) ℂ) (i : m) (j : n) :
    Matrix k l ℂ :=
  Matrix.of fun p q => Z (p, i) (q, j)

private def colDiag {k p : Type*} [DecidableEq k] (η : p → ℂ) : Matrix (k × p) k ℂ :=
  Matrix.of fun pi q => if pi.1 = q then η pi.2 else 0

private theorem l2_opNorm_colDiag_le {k p : Type*} [Fintype k] [DecidableEq k] [Fintype p]
    (η : p → ℂ) :
    ‖colDiag (k := k) η‖ ≤ ‖(WithLp.toLp 2 η : EuclideanSpace ℂ p)‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (le_of_eq ?_)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq (WithLp.toLp 2 η),
    EuclideanSpace.norm_sq_eq x, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have hmv (j : p) : (colDiag (k := k) η *ᵥ x.ofLp) (a, j) = η j * x.ofLp a := by
    simp only [mulVec, dotProduct, colDiag, Matrix.of_apply, ite_mul, zero_mul, sum_ite_eq,
      mem_univ, ite_true]
  change (∑ j : p, ‖(colDiag (k := k) η *ᵥ x.ofLp) (a, j)‖ ^ 2) = _
  simp only [hmv, norm_mul, mul_pow, ← sum_mul]

private theorem norm_matSlice_le {k l m n : Type*} [Fintype k] [Fintype l]
    [DecidableEq l] [Fintype m] [Fintype n] [DecidableEq n]
    (Z : Matrix (k × m) (l × n) ℂ) (i : m) (j : n) :
    ‖matSlice Z i j‖ ≤ ‖Z‖ := by
  classical
  have hfac : matSlice Z i j =
      (colDiag (k := k) (Pi.single i (1 : ℂ)))ᴴ * Z * colDiag (k := l) (Pi.single j (1 : ℂ)) := by
    ext p q
    simp only [matSlice, colDiag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type, Pi.single_apply, apply_ite star, star_one, star_zero, ite_mul,
      zero_mul, mul_ite, mul_zero, one_mul, mul_one, sum_ite_irrel, sum_const_zero,
      sum_ite_eq', mem_univ, ite_true]
  rw [hfac]
  refine ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
    (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  calc ‖colDiag (k := k) (Pi.single i (1 : ℂ))‖ * ‖Z‖ * ‖colDiag (k := l) (Pi.single j (1 : ℂ))‖
      ≤ 1 * ‖Z‖ * 1 := by
        gcongr
        · exact (l2_opNorm_colDiag_le _).trans_eq <| by
            rw [PiLp.toLp_single, PiLp.norm_single, norm_one]
        · exact (l2_opNorm_colDiag_le _).trans_eq <| by
            rw [PiLp.toLp_single, PiLp.norm_single, norm_one]
    _ = ‖Z‖ := by ring

end BlockHelpers

/-! ### Completely bounded norm of linear maps on complex matrix algebras -/

section LinearCB

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The `k`-th matrix amplification of a complex linear map `Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ`,
applying `Φ` blockwise to each `m × m` block of a `(Fin k × m) × (Fin k × m)` matrix
[Paulsen2002]. -/
@[expose] def matrixAmplify (k : ℕ) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix (Fin k × m) (Fin k × m) ℂ →ₗ[ℂ] Matrix (Fin k × n) (Fin k × n) ℂ where
  toFun Z := Matrix.of fun pi qj => Φ (Matrix.of fun i j => Z (pi.1, i) (qj.1, j)) pi.2 qj.2
  map_add' Z₁ Z₂ := by
    ext ⟨p, i⟩ ⟨q, j⟩
    exact congrFun (congrFun (Φ.map_add (Matrix.of fun a b => Z₁ (p, a) (q, b))
      (Matrix.of fun a b => Z₂ (p, a) (q, b))) i) j
  map_smul' c Z := by
    ext ⟨p, i⟩ ⟨q, j⟩
    exact congrFun (congrFun (Φ.map_smul c (Matrix.of fun a b => Z (p, a) (q, b))) i) j

private theorem norm_matrixAmplify_le_sum_basis (k : ℕ) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (Z : Matrix (Fin k × m) (Fin k × m) ℂ) :
    ‖matrixAmplify k Φ Z‖ ≤ (∑ i : m, ∑ j : m, ‖Φ (Matrix.single i j (1 : ℂ))‖) * ‖Z‖ := by
  have hexp : matrixAmplify k Φ Z =
      ∑ i : m, ∑ j : m, matSlice Z i j ⊗ₖ Φ (Matrix.single i j (1 : ℂ)) := by
    ext ⟨p, a⟩ ⟨q, b⟩
    have hblk : (Matrix.of fun i j => Z (p, i) (q, j)) =
        ∑ i : m, ∑ j : m, Z (p, i) (q, j) • Matrix.single i j (1 : ℂ) := by
      simpa only [Matrix.smul_single, smul_eq_mul, mul_one, Matrix.of_apply] using
        Matrix.matrix_eq_sum_single (Matrix.of fun i j => Z (p, i) (q, j))
    simp only [matrixAmplify, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, hblk, map_sum,
      map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply, matSlice]
  rw [hexp]
  calc _ ≤ ∑ i : m, ∑ j : m, ‖matSlice Z i j ⊗ₖ Φ (Matrix.single i j (1 : ℂ))‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ i : m, ∑ j : m, ‖Z‖ * ‖Φ (Matrix.single i j (1 : ℂ))‖ :=
        sum_le_sum fun i _ => sum_le_sum fun j _ =>
          (Cslib.ForMathlib.Matrix.l2_opNorm_kronecker_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_matSlice_le Z i j) (norm_nonneg _))
    _ = _ := by sum_ring

/-- The **completely bounded norm** `‖Φ‖_{cb} = ⨆ k, ‖matrixAmplify (k + 1) Φ‖` of a linear map
between finite-dimensional complex matrix C*-algebras [Paulsen2002]. -/
@[expose] noncomputable def cbNorm (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : ℝ :=
  ⨆ k : ℕ, ‖LinearMap.toContinuousLinearMap (matrixAmplify (k + 1) Φ)‖

private theorem bddAbove_cbNorm (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    BddAbove (Set.range fun k : ℕ =>
      ‖LinearMap.toContinuousLinearMap (matrixAmplify (k + 1) Φ)‖) := by
  refine ⟨∑ i : m, ∑ j : m, ‖Φ (Matrix.single i j (1 : ℂ))‖, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact ContinuousLinearMap.opNorm_le_bound _
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
    (norm_matrixAmplify_le_sum_basis (k + 1) Φ)

/-- The completely bounded norm is nonnegative. -/
theorem cbNorm_nonneg (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : 0 ≤ cbNorm Φ :=
  (norm_nonneg _).trans (le_ciSup (bddAbove_cbNorm Φ) 0)

/-- Upper-bound introduction rule for `cbNorm Φ`. -/
theorem cbNorm_le (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (k : ℕ) (Z : Matrix (Fin (k + 1) × m) (Fin (k + 1) × m) ℂ),
      ‖matrixAmplify (k + 1) Φ Z‖ ≤ C * ‖Z‖) :
    cbNorm Φ ≤ C :=
  ciSup_le fun k => ContinuousLinearMap.opNorm_le_bound _ hC (h k)

/-- Every matrix amplification `matrixAmplify (k + 1) Φ` has operator norm at most `cbNorm Φ`. -/
theorem norm_matrixAmplify_le_cbNorm (k : ℕ) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (Z : Matrix (Fin (k + 1) × m) (Fin (k + 1) × m) ℂ) :
    ‖matrixAmplify (k + 1) Φ Z‖ ≤ cbNorm Φ * ‖Z‖ :=
  ((LinearMap.toContinuousLinearMap (matrixAmplify (k + 1) Φ)).le_opNorm Z).trans
    (mul_le_mul_of_nonneg_right (le_ciSup (bddAbove_cbNorm Φ) k) (norm_nonneg Z))

/-- The operator norm of `Φ` is bounded by its completely bounded norm: `‖Φ‖ ≤ cbNorm Φ`. -/
theorem opNorm_le_cbNorm (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    ‖LinearMap.toContinuousLinearMap Φ‖ ≤ cbNorm Φ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (cbNorm_nonneg Φ) fun X => ?_
  let Z : Matrix (Fin 1 × m) (Fin 1 × m) ℂ := (1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ X
  let e : n ≃ Fin 1 × n := (Equiv.uniqueProd n (Fin 1)).symm
  have hamp : (matrixAmplify 1 Φ Z).submatrix e e = Φ X := by
    ext i j
    have hblk : (Matrix.of fun a b => Z (0, a) (0, b)) = X := by
      ext a b
      simp only [Z, Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
    simp only [Matrix.submatrix_apply, e, Equiv.uniqueProd_symm_apply, Fin.default_eq_zero,
      matrixAmplify, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, hblk]
  calc ‖(LinearMap.toContinuousLinearMap Φ) X‖
      = ‖matrixAmplify 1 Φ Z‖ := by
        rw [LinearMap.coe_toContinuousLinearMap', ← hamp, Matrix.l2_opNorm_submatrix_equiv]
    _ ≤ cbNorm Φ * ‖Z‖ := norm_matrixAmplify_le_cbNorm 0 Φ Z
    _ ≤ cbNorm Φ * ‖X‖ :=
        mul_le_mul_of_nonneg_left (l2_opNorm_one_kronecker_le X) (cbNorm_nonneg Φ)

/-! ### Kraus operators and completely positive identity at `1` -/

private theorem kronecker_sum_right {ι k l p q : Type*} (s : Finset ι)
    (A : Matrix k l ℂ) (B : ι → Matrix p q ℂ) :
    A ⊗ₖ (∑ t ∈ s, B t) = ∑ t ∈ s, A ⊗ₖ B t := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp only [kroneckerMap_apply, Matrix.sum_apply, mul_sum]

/-- Elementary / Kraus operator `X ↦ ∑ t, V t * X * (W t)ᴴ` on complex matrices [Paulsen2002].

API boundary note: `Cslib.Quantum.ErrorCorrection.krausApply` (in
`CslibFrontier.Foundations.Quantum.ErrorCorrection.KnillLaflamme`) is a symmetric single-family
function `ρ ↦ ∑ a, E a * ρ * (E a)ᴴ` in a QECC leaf module, whereas `krausMap` packages the
asymmetric two-family operator `V, W` as a `ℂ`-linear map for completely bounded norm analysis. -/
@[expose] def krausMap {ι : Type*} [Fintype ι] (V W : ι → Matrix n m ℂ) :
    Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := ∑ t : ι, V t * X * (W t)ᴴ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul, sum_add_distrib]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul, smul_sum]

private theorem inner_toLp_mulVec_mul {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (A : Matrix α β ℂ) (B : Matrix β γ ℂ) (x : EuclideanSpace ℂ α) (y : γ → ℂ) :
    inner ℂ x (WithLp.toLp 2 ((A * B) *ᵥ y)) =
      inner ℂ (WithLp.toLp 2 (Aᴴ *ᵥ x.ofLp)) (WithLp.toLp 2 (B *ᵥ y)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm, dotProduct_comm (B *ᵥ y), star_mulVec, conjTranspose_conjTranspose,
    ← dotProduct_mulVec, mulVec_mulVec]

omit [DecidableEq m] in
private theorem sum_norm_sq_kronecker_conjTranspose_mulVec_le {ι : Type*} [Fintype ι] (k : ℕ)
    (V : ι → Matrix n m ℂ) {x : EuclideanSpace ℂ (Fin k × n)} (hx : ‖x‖ = 1) :
    ∑ t : ι, ‖(WithLp.toLp 2
        (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (V t)ᴴ) *ᵥ x.ofLp) :
          EuclideanSpace ℂ (Fin k × m))‖ ^ 2 ≤
      ‖∑ t : ι, V t * (V t)ᴴ‖ := by
  classical
  let S : Matrix (Fin k × n) (Fin k × n) ℂ :=
    (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ∑ t : ι, V t * (V t)ᴴ
  have heq : ((∑ t : ι, ‖(WithLp.toLp 2
      (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (V t)ᴴ) *ᵥ x.ofLp) :
        EuclideanSpace ℂ (Fin k × m))‖ ^ 2 : ℝ) : ℂ) =
      inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) S x) := by
    rw [Complex.ofReal_sum, show S = ∑ t : ι, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ V t) *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (V t)ᴴ) by
      simp only [S, kronecker_sum_right, ← Matrix.mul_kronecker_mul, Matrix.mul_one],
      map_sum, _root_.sum_apply, inner_sum]
    refine sum_congr rfl fun t _ => ?_
    change _ = inner ℂ x (WithLp.toLp 2 ((((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ V t) *
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (V t)ᴴ)) *ᵥ x.ofLp))
    rw [inner_toLp_mulVec_mul, conjTranspose_kronecker, conjTranspose_one,
      inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  calc _ = (inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) S x)).re := by rw [← heq, Complex.ofReal_re]
    _ ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) S x‖ :=
          (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) _ _)
    _ ≤ ‖S‖ := by
          rw [hx, one_mul]
          exact (Matrix.l2_opNorm_mulVec S x).trans_eq (by rw [hx, mul_one])
    _ ≤ ‖∑ t : ι, V t * (V t)ᴴ‖ := l2_opNorm_one_kronecker_le _

omit [DecidableEq m] [Fintype n] [DecidableEq n] in
private theorem matrixAmplify_krausMap_eq {ι : Type*} [Fintype ι] (k : ℕ)
    (V W : ι → Matrix n m ℂ) (Z : Matrix (Fin k × m) (Fin k × m) ℂ) :
    matrixAmplify k (krausMap V W) Z =
      ∑ t : ι, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ V t) * Z *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (W t)ᴴ) := by
  ext ⟨p, i⟩ ⟨q, j⟩
  simp only [matrixAmplify, krausMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, ite_mul, zero_mul, one_mul, mul_ite, mul_zero,
    sum_ite_irrel, sum_const_zero, sum_ite_eq, sum_ite_eq', mem_univ, ite_true]

/-- **Uniform amplification bound for Kraus / elementary maps** [Paulsen2002]:
`‖matrixAmplify k (krausMap V W) Z‖ ≤ √‖∑ t, V t * (V t)ᴴ‖ * √‖∑ t, W t * (W t)ᴴ‖ * ‖Z‖`. -/
theorem norm_matrixAmplify_kraus_le {ι : Type*} [Fintype ι] (k : ℕ)
    (V W : ι → Matrix n m ℂ) (Z : Matrix (Fin k × m) (Fin k × m) ℂ) :
    ‖matrixAmplify k (krausMap V W) Z‖ ≤
      √‖∑ t : ι, V t * (V t)ᴴ‖ * √‖∑ t : ι, W t * (W t)ᴴ‖ * ‖Z‖ := by
  rw [matrixAmplify_krausMap_eq]
  set S : Matrix (Fin k × n) (Fin k × n) ℂ :=
    ∑ t : ι, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ V t) * Z *
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (W t)ᴴ)
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) S‖ ≤ _
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le (by positivity) fun y x hy hx => ?_
  let vx (t : ι) : EuclideanSpace ℂ (Fin k × m) :=
    WithLp.toLp 2 (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (V t)ᴴ) *ᵥ x.ofLp)
  let wy (t : ι) : EuclideanSpace ℂ (Fin k × m) :=
    WithLp.toLp 2 (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (W t)ᴴ) *ᵥ y.ofLp)
  have hxy : inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) S y) =
      ∑ t : ι, inner ℂ (vx t) (Matrix.toEuclideanCLM (𝕜 := ℂ) Z (wy t)) := by
    simp only [S, Matrix.mul_assoc, map_sum, _root_.sum_apply, inner_sum]
    refine sum_congr rfl fun t _ => ?_
    change inner ℂ x (WithLp.toLp 2 ((((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ V t) *
      (Z * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (W t)ᴴ))) *ᵥ y.ofLp)) = _
    rw [inner_toLp_mulVec_mul, conjTranspose_kronecker, conjTranspose_one, ← mulVec_mulVec]
    rfl
  have hre : RCLike.re (inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) S y) x) ≤
      ‖inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) S y)‖ := by
    rw [RCLike.re_to_complex, ← inner_conj_symm, Complex.conj_re]
    exact Complex.re_le_norm _
  refine hre.trans ?_
  rw [hxy]
  calc ‖∑ t : ι, inner ℂ (vx t) (Matrix.toEuclideanCLM (𝕜 := ℂ) Z (wy t))‖
      ≤ ∑ t : ι, ‖vx t‖ * (‖Z‖ * ‖wy t‖) :=
        (norm_sum_le _ _).trans <| sum_le_sum fun t _ =>
          (norm_inner_le_norm (𝕜 := ℂ) (vx t) _).trans
            (mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℂ) Z).le_opNorm (wy t))
              (norm_nonneg _))
    _ = ‖Z‖ * ∑ t : ι, ‖vx t‖ * ‖wy t‖ := by sum_ring
    _ ≤ ‖Z‖ * (√(∑ t : ι, ‖vx t‖ ^ 2) * √(∑ t : ι, ‖wy t‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt univ _ _) (norm_nonneg Z)
    _ ≤ ‖Z‖ * (√‖∑ t : ι, V t * (V t)ᴴ‖ * √‖∑ t : ι, W t * (W t)ᴴ‖) := by
        gcongr
        · exact sum_norm_sq_kronecker_conjTranspose_mulVec_le k V hx
        · exact sum_norm_sq_kronecker_conjTranspose_mulVec_le k W hy
    _ = _ := by ring

/-- Completely bounded norm bound for a Kraus / elementary operator [Paulsen2002]:
`cbNorm (krausMap V W) ≤ √‖∑ t, V t * (V t)ᴴ‖ * √‖∑ t, W t * (W t)ᴴ‖`. -/
theorem cbNorm_kraus_le {ι : Type*} [Fintype ι] (V W : ι → Matrix n m ℂ) :
    cbNorm (krausMap V W) ≤ √‖∑ t : ι, V t * (V t)ᴴ‖ * √‖∑ t : ι, W t * (W t)ᴴ‖ :=
  cbNorm_le _ (by positivity) fun k Z => norm_matrixAmplify_kraus_le (k + 1) V W Z

/-- **Completely positive Kraus maps attain their completely bounded norm at `1`**
[Paulsen2002]: `cbNorm (krausMap V V) = ‖krausMap V V 1‖`. -/
theorem cbNorm_kraus_self_eq_norm_one {ι : Type*} [Fintype ι]
    (V : ι → Matrix n m ℂ) :
    cbNorm (krausMap V V) = ‖krausMap V V 1‖ := by
  refine le_antisymm ?_ ?_
  · refine (cbNorm_kraus_le V V).trans_eq ?_
    rw [Real.mul_self_sqrt (norm_nonneg _)]
    simp only [krausMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_one]
  · have h1 : ‖(1 : Matrix m m ℂ)‖ ≤ 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp
    exact ((LinearMap.toContinuousLinearMap (krausMap V V)).le_opNorm 1).trans <|
      ((mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (mul_one _)).trans
        (opNorm_le_cbNorm _)

/-! ### Tomiyama's exact evaluation of the completely bounded norm of matrix transpose -/

/-- The `ℓ²` operator norm of `(Matrix.transposeLinearEquiv m m ℂ ℂ).toLinearMap` on
`Matrix m m ℂ` is `1` (for nonempty `m`). -/
theorem opNorm_transpose [Nonempty m] :
    ‖LinearMap.toContinuousLinearMap
      ((Matrix.transposeLinearEquiv m m ℂ ℂ).toLinearMap)‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => ?_) ?_
  · rw [one_mul, LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_toLinearMap,
      transposeLinearEquiv_apply, Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
    let sx : EuclideanSpace ℂ m := WithLp.toLp 2 (star x.ofLp)
    have hsx : ‖sx‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simp only [EuclideanSpace.norm_sq_eq, sx, Pi.star_apply, norm_star]
    have hmv : ‖(EuclideanSpace.equiv m ℂ).symm (Aᵀ *ᵥ x.ofLp)‖ =
        ‖(EuclideanSpace.equiv m ℂ).symm (Aᴴ *ᵥ sx.ofLp)‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine sum_congr rfl fun i _ => ?_
        have hst : (Aᵀ *ᵥ x.ofLp) i = star ((Aᴴ *ᵥ sx.ofLp) i) := by
          simp only [mulVec, dotProduct, sx, Pi.star_apply, conjTranspose_apply, transpose_apply,
            star_sum, star_mul', star_star]
        change ‖(Aᵀ *ᵥ x.ofLp) i‖ ^ 2 = ‖(Aᴴ *ᵥ sx.ofLp) i‖ ^ 2
        rw [hst, norm_star]
    exact (hmv.trans_le (Matrix.l2_opNorm_mulVec Aᴴ sx)).trans_eq
      (by rw [Matrix.l2_opNorm_conjTranspose, hsx])
  · simpa using (LinearMap.toContinuousLinearMap
      ((Matrix.transposeLinearEquiv m m ℂ ℂ).toLinearMap)).le_opNorm (1 : Matrix m m ℂ)

private theorem card_le_cbNorm_transpose [Nonempty m] :
    (Fintype.card m : ℝ) ≤
      cbNorm ((Matrix.transposeLinearEquiv m m ℂ ℂ).toLinearMap) := by
  set k : ℕ := Fintype.card m - 1
  have hk : k + 1 = Fintype.card m := Nat.sub_add_cancel Fintype.card_pos
  let e : Fin (k + 1) ≃ m := (finCongr hk).trans (Fintype.equivFin m).symm
  let σ : Fin (k + 1) × m ≃ Fin (k + 1) × m :=
    (Equiv.prodComm (Fin (k + 1)) m).trans (e.symm.prodCongr e)
  let U : Matrix (Fin (k + 1) × m) (Fin (k + 1) × m) ℂ :=
    (1 : Matrix (Fin (k + 1) × m) (Fin (k + 1) × m) ℂ).submatrix σ (Equiv.refl _)
  have hU : ‖U‖ = 1 := by rw [Matrix.l2_opNorm_submatrix_equiv, norm_one]
  let v : EuclideanSpace ℂ (Fin (k + 1) × m) :=
    WithLp.toLp 2 fun pi => if pi.2 = e pi.1 then 1 else 0
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun hv0 =>
    (one_ne_zero (α := ℂ)) (by simpa [v] using congrFun (congrArg WithLp.ofLp hv0) (0, e 0))
  let τ := (Matrix.transposeLinearEquiv m m ℂ ℂ).toLinearMap
  have heig : matrixAmplify (k + 1) τ U *ᵥ v.ofLp = (Fintype.card m : ℂ) • v.ofLp := by
    ext ⟨p, i⟩
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, matrixAmplify, τ,
      LinearEquiv.coe_toLinearMap, transposeLinearEquiv_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.of_apply, U, Matrix.submatrix_apply, Equiv.refl_apply, Matrix.one_apply, σ,
      Equiv.trans_apply, Equiv.prodComm_apply, Equiv.prodCongr_apply, Prod.map_apply,
      Prod.swap_prod_mk, Prod.mk.injEq, e.symm_apply_eq, v, Pi.smul_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    by_cases hip : i = e p <;> simp [hip, Ne.symm, hk]
  have hbd : (Fintype.card m : ℝ) * ‖v‖ ≤ cbNorm τ * ‖v‖ :=
    calc (Fintype.card m : ℝ) * ‖v‖
        = ‖(EuclideanSpace.equiv _ ℂ).symm (matrixAmplify (k + 1) τ U *ᵥ v.ofLp)‖ := by
          rw [heig, map_smul, norm_smul, Complex.norm_natCast]
          rfl
      _ ≤ (cbNorm τ * ‖U‖) * ‖v‖ :=
          (Matrix.l2_opNorm_mulVec _ v).trans
            (mul_le_mul_of_nonneg_right (norm_matrixAmplify_le_cbNorm k τ U) hv_pos.le)
      _ = cbNorm τ * ‖v‖ := by rw [hU, mul_one]
  exact le_of_mul_le_mul_right hbd hv_pos

/-- **Tomiyama's theorem** [Tomiyama1983]: the completely bounded norm of the
transpose map `(Matrix.transposeLinearEquiv m m ℂ ℂ).toLinearMap` is `Fintype.card m`.
Together with `opNorm_transpose`, this gives `‖transpose‖ = 1 < cbNorm transpose` whenever
`2 ≤ Fintype.card m`. -/
theorem cbNorm_transpose :
    cbNorm ((Matrix.transposeLinearEquiv m m ℂ ℂ).toLinearMap) = Fintype.card m := by
  by_cases hm : Nonempty m
  · have := hm
    let V (p : m × m) : Matrix m m ℂ := Matrix.single p.2 p.1 (1 : ℂ)
    have hkraus : ((Matrix.transposeLinearEquiv m m ℂ ℂ).toLinearMap) =
        krausMap V (fun p => Matrix.single p.1 p.2 (1 : ℂ)) := by
      ext X i j
      simp only [LinearEquiv.coe_toLinearMap, transposeLinearEquiv_apply, krausMap,
        LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Fintype.sum_prod_type, V,
        conjTranspose_single, star_one,
        Matrix.mul_apply, Matrix.single_apply, ite_and, ite_mul, zero_mul, one_mul, mul_ite,
        mul_zero, mul_one, sum_ite_irrel, sum_const_zero, sum_ite_eq, sum_ite_eq', mem_univ,
        ite_true]
      rfl
    have hW : ∑ p : m × m,
        Matrix.single p.1 p.2 (1 : ℂ) * (Matrix.single p.1 p.2 (1 : ℂ) : Matrix m m ℂ)ᴴ =
        (Fintype.card m : ℂ) • (1 : Matrix m m ℂ) := by
      ext a b
      simp only [Fintype.sum_prod_type, Matrix.sum_apply, conjTranspose_single, star_one,
        Matrix.single_mul_single_same, mul_one, Matrix.single_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, ite_and, sum_ite_irrel, sum_const_zero, sum_ite_eq',
        mem_univ, ite_true]
      split_ifs <;> simp
    have hV : ∑ p : m × m, V p * (V p)ᴴ = (Fintype.card m : ℂ) • (1 : Matrix m m ℂ) := by
      rw [← Equiv.sum_comp (Equiv.prodComm m m)]
      exact hW
    refine le_antisymm ?_ card_le_cbNorm_transpose
    rw [hkraus]
    refine (cbNorm_kraus_le _ _).trans_eq ?_
    rw [hV, hW, Real.mul_self_sqrt (norm_nonneg _), norm_smul, norm_one, mul_one,
      Complex.norm_natCast]
  · have : IsEmpty m := not_nonempty_iff.mp hm
    refine le_antisymm ?_ (by simpa [Fintype.card_eq_zero] using cbNorm_nonneg _)
    simpa [Fintype.card_eq_zero] using
      cbNorm_le _ le_rfl fun k Z => by simp [Subsingleton.elim (matrixAmplify (k + 1) _ Z) 0]

end LinearCB

/-! ### Bilinear matrix amplifications and Christensen–Sinclair dominance -/

section BilinCB

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The `k`-th matrix-product amplification of a bilinear form
`B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ`, evaluating `(p, q)` as
`∑ r, B (X_{p, r}) (Y_{r, q})` on the `m × m` and `n × n` blocks of `X` and `Y`
[ChristensenSinclair1987]. -/
@[expose] def bilinAmplify (k : ℕ) (B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ)
    (X : Matrix (Fin k × m) (Fin k × m) ℂ) (Y : Matrix (Fin k × n) (Fin k × n) ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun p q =>
    ∑ r : Fin k, B (Matrix.of fun i j => X (p, i) (r, j)) (Matrix.of fun i j => Y (r, i) (q, j))

private theorem norm_bilinAmplify_le_sum_basis (k : ℕ)
    (B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ)
    (X : Matrix (Fin k × m) (Fin k × m) ℂ) (Y : Matrix (Fin k × n) (Fin k × n) ℂ) :
    ‖bilinAmplify k B X Y‖ ≤
      (∑ i : m, ∑ j : m, ∑ a : n, ∑ b : n,
        ‖B (Matrix.single i j (1 : ℂ)) (Matrix.single a b (1 : ℂ))‖) * ‖X‖ * ‖Y‖ := by
  have hexp : bilinAmplify k B X Y = ∑ i : m, ∑ j : m, ∑ a : n, ∑ b : n,
      B (Matrix.single i j (1 : ℂ)) (Matrix.single a b (1 : ℂ)) •
        (matSlice X i j * matSlice Y a b) := by
    ext p q
    simp only [bilinAmplify, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, matSlice]
    have hterm (r : Fin k) :
        B (Matrix.of fun i j => X (p, i) (r, j)) (Matrix.of fun a b => Y (r, a) (q, b)) =
        ∑ i : m, ∑ j : m, ∑ a : n, ∑ b : n,
          B (Matrix.single i j (1 : ℂ)) (Matrix.single a b (1 : ℂ)) *
            (X (p, i) (r, j) * Y (r, a) (q, b)) := by
      have hX : (Matrix.of fun i j => X (p, i) (r, j)) =
          ∑ i : m, ∑ j : m, X (p, i) (r, j) • Matrix.single i j (1 : ℂ) := by
        simpa only [Matrix.smul_single, smul_eq_mul, mul_one, Matrix.of_apply] using
          Matrix.matrix_eq_sum_single (Matrix.of fun i j => X (p, i) (r, j))
      have hY : (Matrix.of fun a b => Y (r, a) (q, b)) =
          ∑ a : n, ∑ b : n, Y (r, a) (q, b) • Matrix.single a b (1 : ℂ) := by
        simpa only [Matrix.smul_single, smul_eq_mul, mul_one, Matrix.of_apply] using
          Matrix.matrix_eq_sum_single (Matrix.of fun a b => Y (r, a) (q, b))
      rw [hX, hY]
      sum_ring [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    sum_ring [hterm]
  rw [hexp]
  calc _ ≤ ∑ i : m, ∑ j : m, ∑ a : n, ∑ b : n,
          ‖B (Matrix.single i j (1 : ℂ)) (Matrix.single a b (1 : ℂ))‖ *
            ‖matSlice X i j * matSlice Y a b‖ :=
        (norm_sum_le _ _).trans <| sum_le_sum fun _ _ => (norm_sum_le _ _).trans <|
          sum_le_sum fun _ _ => (norm_sum_le _ _).trans <| sum_le_sum fun _ _ =>
            (norm_sum_le _ _).trans <| sum_le_sum fun _ _ => (norm_smul _ _).le
    _ ≤ ∑ i : m, ∑ j : m, ∑ a : n, ∑ b : n,
          ‖B (Matrix.single i j (1 : ℂ)) (Matrix.single a b (1 : ℂ))‖ * (‖X‖ * ‖Y‖) := by
        gcongr with i _ j _ a _ b _
        exact (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul (norm_matSlice_le X i j) (norm_matSlice_le Y a b)
            (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp only [← sum_mul, mul_assoc]

/-- **Christensen–Sinclair completely bounded norm** of a complex bilinear form on matrix algebras
[ChristensenSinclair1987]: `⨆ k, ⨆ ‖X‖ ≤ 1, ⨆ ‖Y‖ ≤ 1, ‖bilinAmplify (k + 1) B X Y‖`. -/
@[expose] noncomputable def bilinCBNorm (B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ) : ℝ :=
  ⨆ (k : ℕ), ⨆ (X : {X : Matrix (Fin (k + 1) × m) (Fin (k + 1) × m) ℂ // ‖X‖ ≤ 1}),
    ⨆ (Y : {Y : Matrix (Fin (k + 1) × n) (Fin (k + 1) × n) ℂ // ‖Y‖ ≤ 1}),
      ‖bilinAmplify (k + 1) B X.val Y.val‖

private theorem norm_bilinAmplify_unit_le (B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ) (k : ℕ)
    (X : {X : Matrix (Fin (k + 1) × m) (Fin (k + 1) × m) ℂ // ‖X‖ ≤ 1})
    (Y : {Y : Matrix (Fin (k + 1) × n) (Fin (k + 1) × n) ℂ // ‖Y‖ ≤ 1}) :
    ‖bilinAmplify (k + 1) B X.val Y.val‖ ≤
      ∑ i : m, ∑ j : m, ∑ a : n, ∑ b : n,
        ‖B (Matrix.single i j (1 : ℂ)) (Matrix.single a b (1 : ℂ))‖ := by
  have hC : 0 ≤ ∑ i : m, ∑ j : m, ∑ a : n, ∑ b : n,
      ‖B (Matrix.single i j (1 : ℂ)) (Matrix.single a b (1 : ℂ))‖ := by positivity
  exact (norm_bilinAmplify_le_sum_basis (k + 1) B X.val Y.val).trans <|
    (mul_le_mul (mul_le_mul_of_nonneg_left X.property hC) Y.property
      (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Upper-bound introduction rule for `bilinCBNorm B`. -/
theorem bilinCBNorm_le (B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ) {C : ℝ}
    (h : ∀ (k : ℕ) (X : Matrix (Fin (k + 1) × m) (Fin (k + 1) × m) ℂ)
        (Y : Matrix (Fin (k + 1) × n) (Fin (k + 1) × n) ℂ),
      ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → ‖bilinAmplify (k + 1) B X Y‖ ≤ C) :
    bilinCBNorm B ≤ C := by
  refine ciSup_le fun k => ?_
  have : Nonempty {X : Matrix (Fin (k + 1) × m) (Fin (k + 1) × m) ℂ // ‖X‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
  have : Nonempty {Y : Matrix (Fin (k + 1) × n) (Fin (k + 1) × n) ℂ // ‖Y‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
  exact ciSup_le fun X => ciSup_le fun Y => h k X.val Y.val X.property Y.property

/-- The bilinear operator norm is bounded by the bilinear completely bounded norm:
`bilinOpNorm B ≤ bilinCBNorm B`. -/
theorem bilinOpNorm_le_bilinCBNorm (B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ) :
    bilinOpNorm B ≤ bilinCBNorm B := by
  let C := ∑ i : m, ∑ j : m, ∑ a : n, ∑ b : n,
    ‖B (Matrix.single i j (1 : ℂ)) (Matrix.single a b (1 : ℂ))‖
  have hbk : BddAbove (Set.range fun k : ℕ =>
      ⨆ X : {Z : Matrix (Fin (k + 1) × m) (Fin (k + 1) × m) ℂ // ‖Z‖ ≤ 1},
        ⨆ Y : {Z : Matrix (Fin (k + 1) × n) (Fin (k + 1) × n) ℂ // ‖Z‖ ≤ 1},
          ‖bilinAmplify (k + 1) B X.val Y.val‖) :=
    ⟨C, Set.forall_mem_range.mpr fun k => by
      have : Nonempty {Z : Matrix (Fin (k + 1) × m) (Fin (k + 1) × m) ℂ // ‖Z‖ ≤ 1} :=
        ⟨⟨0, by simp⟩⟩
      have : Nonempty {Z : Matrix (Fin (k + 1) × n) (Fin (k + 1) × n) ℂ // ‖Z‖ ≤ 1} :=
        ⟨⟨0, by simp⟩⟩
      exact ciSup_le fun X => ciSup_le (norm_bilinAmplify_unit_le B k X)⟩
  refine bilinOpNorm_le B fun X Y hX hY => ?_
  let X' : {Z : Matrix (Fin 1 × m) (Fin 1 × m) ℂ // ‖Z‖ ≤ 1} :=
    ⟨(1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ X, (l2_opNorm_one_kronecker_le X).trans hX⟩
  let Y' : {Z : Matrix (Fin 1 × n) (Fin 1 × n) ℂ // ‖Z‖ ≤ 1} :=
    ⟨(1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ Y, (l2_opNorm_one_kronecker_le Y).trans hY⟩
  have hbx : BddAbove (Set.range fun X : {Z : Matrix (Fin 1 × m) (Fin 1 × m) ℂ // ‖Z‖ ≤ 1} =>
      ⨆ Y : {Z : Matrix (Fin 1 × n) (Fin 1 × n) ℂ // ‖Z‖ ≤ 1},
        ‖bilinAmplify 1 B X.val Y.val‖) :=
    ⟨C, Set.forall_mem_range.mpr fun X => by
      have : Nonempty {Z : Matrix (Fin 1 × n) (Fin 1 × n) ℂ // ‖Z‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
      exact ciSup_le (norm_bilinAmplify_unit_le B 0 X)⟩
  have hamp : bilinAmplify 1 B X'.val Y'.val = Matrix.diagonal fun _ : Fin 1 => B X Y := by
    ext p q
    fin_cases p
    fin_cases q
    simp [bilinAmplify, show (Matrix.of fun i j => X'.val (0, i) (0, j)) = X by ext; simp [X'],
      show (Matrix.of fun i j => Y'.val (0, i) (0, j)) = Y by ext; simp [Y']]
  have hnorm : ‖bilinAmplify 1 B X'.val Y'.val‖ = ‖B X Y‖ := by
    rw [hamp, Matrix.l2_opNorm_diagonal]
    simp [Pi.norm_def]
  exact hnorm ▸ ((le_ciSup
    ⟨C, Set.forall_mem_range.mpr (norm_bilinAmplify_unit_le B 0 X')⟩ Y').trans
    (le_ciSup hbx X')).trans (le_ciSup hbk 0)

/-- Sandwiched bilinear form `B(X, Y) = star ξ ⬝ᵥ ((X * M * Y) *ᵥ η)` on matrix algebras
[ChristensenSinclair1987]. -/
@[expose] def sandwichedBilin (ξ : m → ℂ) (M : Matrix m n ℂ) (η : n → ℂ) :
    Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ where
  toFun X :=
    { toFun := fun Y => star ξ ⬝ᵥ ((X * M * Y) *ᵥ η)
      map_add' := fun _ _ => by simp [Matrix.mul_add, Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun _ _ => by simp [Matrix.mul_smul, Matrix.smul_mulVec, dotProduct_smul] }
  map_add' _ _ := by ext; simp [Matrix.add_mul, Matrix.add_mulVec, dotProduct_add]
  map_smul' _ _ := by ext; simp [Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul]

omit [DecidableEq m] [DecidableEq n] in
private theorem bilinAmplify_sandwiched_eq (k : ℕ) (ξ : m → ℂ) (M : Matrix m n ℂ) (η : n → ℂ)
    (X : Matrix (Fin k × m) (Fin k × m) ℂ) (Y : Matrix (Fin k × n) (Fin k × n) ℂ) :
    bilinAmplify k (sandwichedBilin ξ M η) X Y =
      (colDiag (k := Fin k) ξ)ᴴ * X * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M) * Y *
        colDiag (k := Fin k) η := by
  ext p q
  simp only [bilinAmplify, sandwichedBilin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, colDiag, Matrix.conjTranspose_apply,
    kroneckerMap_apply, Matrix.one_apply, apply_ite star, star_zero, ite_mul, zero_mul, one_mul,
    mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true,
    dotProduct, mulVec, Pi.star_apply]
  simp_rw [sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  sum_ring

/-- **Christensen–Sinclair operator-norm dominance for sandwiched bilinear forms**
[ChristensenSinclair1987]:
`‖bilinAmplify k (sandwichedBilin ξ M η) X Y‖ ≤ ‖ξ‖₂ * ‖M‖ * ‖η‖₂ * ‖X‖ * ‖Y‖` for every `k`. -/
theorem norm_bilinAmplify_sandwiched_le (k : ℕ) (ξ : m → ℂ) (M : Matrix m n ℂ) (η : n → ℂ)
    (X : Matrix (Fin k × m) (Fin k × m) ℂ) (Y : Matrix (Fin k × n) (Fin k × n) ℂ) :
    ‖bilinAmplify k (sandwichedBilin ξ M η) X Y‖ ≤
      ‖(WithLp.toLp 2 ξ : EuclideanSpace ℂ m)‖ * ‖M‖ *
        ‖(WithLp.toLp 2 η : EuclideanSpace ℂ n)‖ * ‖X‖ * ‖Y‖ := by
  rw [bilinAmplify_sandwiched_eq]
  calc _ ≤ (((‖(colDiag (k := Fin k) ξ)ᴴ‖ * ‖X‖) * ‖(1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M‖) * ‖Y‖) *
          ‖colDiag (k := Fin k) η‖ := by
        refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact Matrix.l2_opNorm_mul _ _
    _ ≤ (((‖(WithLp.toLp 2 ξ : EuclideanSpace ℂ m)‖ * ‖X‖) * ‖M‖) * ‖Y‖) *
          ‖(WithLp.toLp 2 η : EuclideanSpace ℂ n)‖ := by
        rw [Matrix.l2_opNorm_conjTranspose]
        gcongr
        · exact l2_opNorm_colDiag_le ξ
        · exact l2_opNorm_one_kronecker_le M
        · exact l2_opNorm_colDiag_le η
    _ = _ := by ring

/-- Completely bounded norm bound for a sandwiched bilinear form [ChristensenSinclair1987]:
`bilinCBNorm (sandwichedBilin ξ M η) ≤ ‖ξ‖₂ * ‖M‖ * ‖η‖₂`. -/
theorem bilinCBNorm_sandwiched_le (ξ : m → ℂ) (M : Matrix m n ℂ) (η : n → ℂ) :
    bilinCBNorm (sandwichedBilin ξ M η) ≤
      ‖(WithLp.toLp 2 ξ : EuclideanSpace ℂ m)‖ * ‖M‖ *
        ‖(WithLp.toLp 2 η : EuclideanSpace ℂ n)‖ :=
  bilinCBNorm_le _ fun k X Y hX hY =>
    (norm_bilinAmplify_sandwiched_le (k + 1) ξ M η X Y).trans <| by
      calc _ ≤ ‖(WithLp.toLp 2 ξ : EuclideanSpace ℂ m)‖ * ‖M‖ *
              ‖(WithLp.toLp 2 η : EuclideanSpace ℂ n)‖ * 1 * 1 := by gcongr
        _ = _ := by ring

/-! ### Exact operator and completely bounded norms of the trace pairing -/

/-- The trace pairing `(X, Y) ↦ (X * Y).trace` on `Matrix m m ℂ`. -/
@[expose] def traceBilin (m : Type*) [Fintype m] :
    Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ →ₗ[ℂ] ℂ where
  toFun X :=
    { toFun := fun Y => (X * Y).trace
      map_add' := fun _ _ => by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun _ _ => by rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }
  map_add' _ _ := by ext; simp [Matrix.add_mul]
  map_smul' _ _ := by ext; simp

private theorem card_le_bilinOpNorm_traceBilin :
    (Fintype.card m : ℝ) ≤ bilinOpNorm (traceBilin m) := by
  by_cases hm : Nonempty m
  · have := hm
    simpa [traceBilin] using norm_bilin_le_bilinOpNorm_of_norm_le_one (traceBilin m)
      (X := (1 : Matrix m m ℂ)) (Y := (1 : Matrix m m ℂ)) norm_one.le norm_one.le
  · have : IsEmpty m := not_nonempty_iff.mp hm
    simpa [Fintype.card_eq_zero] using bilinOpNorm_nonneg (traceBilin m)

/-- Exact bilinear completely bounded norm of the trace pairing:
`bilinCBNorm (traceBilin m) = Fintype.card m`, matching `bilinOpNorm_traceBilin`. -/
theorem bilinCBNorm_traceBilin : bilinCBNorm (traceBilin m) = Fintype.card m := by
  have hub : bilinCBNorm (traceBilin m) ≤ ∑ _i : m, (1 : ℝ) := by
    refine bilinCBNorm_le _ fun k X Y hX hY => ?_
    have hamp : bilinAmplify (k + 1) (traceBilin m) X Y = ∑ i : m, matSlice (X * Y) i i := by
      ext p q
      simp only [bilinAmplify, traceBilin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
        Matrix.trace, Matrix.diag, Matrix.sum_apply, matSlice, Matrix.mul_apply,
        Fintype.sum_prod_type]
      exact sum_comm
    rw [hamp]
    exact (norm_sum_le _ _).trans <| sum_le_sum fun i _ =>
      (norm_matSlice_le (X * Y) i i).trans ((Matrix.l2_opNorm_mul X Y).trans
        ((mul_le_mul hX hY (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)))
  exact le_antisymm (by simpa using hub)
    (card_le_bilinOpNorm_traceBilin.trans (bilinOpNorm_le_bilinCBNorm _))

/-- Exact bilinear operator norm of the trace pairing:
`bilinOpNorm (traceBilin m) = Fintype.card m`. -/
theorem bilinOpNorm_traceBilin : bilinOpNorm (traceBilin m) = Fintype.card m :=
  le_antisymm ((bilinOpNorm_le_bilinCBNorm _).trans bilinCBNorm_traceBilin.le)
    card_le_bilinOpNorm_traceBilin

end BilinCB

end Cslib.Analysis.Grothendieck
