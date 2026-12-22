/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.TableRegister

/-!
# Uniform table vectors and their slices

`allPlus` appends a uniform superposition of tables to a device vector. The product
operator lemmas let us reason about one address at a time. Given a device operator `K T`
for each table `T`, the controlled operator `ctrl K` acts on all tables coherently.
This is the table purification used in [Zhandry2019].

## Main results

* `norm_allPlus` shows that adjoining the table preserves the norm of the device vector.
* `sum_slice_ctrl_allPlus` evaluates the sum over table slices after the controlled
  operation as a uniform average with signed weights.
* `norm_sq_scoreOp_mul_ctrl_allPlus` expresses the same average as a squared norm
  when the weights are nonnegative.
-/

public section

namespace Cslib.Quantum.PurifiedOracle

open Matrix Finset Function TableRegister

open scoped Kronecker

variable {X : Type*} {V : X → Type*} {D : Type*}

section Plus

variable [∀ x, Fintype (V x)]

variable (V) in
/-- The **uniform unit vector** `|+⟩ = |V x|^{-1/2} ∑ v, |v⟩` on the register `x`. -/
@[expose]
noncomputable def plus (x : X) : EuclideanSpace ℂ (V x) :=
  WithLp.toLp 2 fun _ => (((√(Fintype.card (V x) : ℝ))⁻¹ : ℝ) : ℂ)

@[simp] theorem plus_apply (x : X) (v : V x) :
    (plus V x).ofLp v = (((√(Fintype.card (V x) : ℝ))⁻¹ : ℝ) : ℂ) :=
  rfl

end Plus

section AllPlus

variable [Fintype X] [∀ x, Fintype (V x)]

/-- The **purified state** `ψ ⊗ |+⟩^X`, with amplitude `ψ d · ∏ x, ⟨T x|+⟩` at `(d, T)`. -/
@[expose]
noncomputable def allPlus (ψ : EuclideanSpace ℂ D) : EuclideanSpace ℂ (D × Table V) :=
  WithLp.toLp 2 fun p => ψ.ofLp p.1 * ∏ x, (plus V x).ofLp (p.2 x)

theorem allPlus_apply (ψ : EuclideanSpace ℂ D) (d : D) (T : Table V) :
    (allPlus ψ).ofLp (d, T) = ψ.ofLp d * ∏ x, (plus V x).ofLp (T x) :=
  rfl

variable [DecidableEq X]

/-- Every amplitude of `|+⟩^X` is `|Table|^{-1/2}`. -/
theorem prod_plus_apply (T : Table V) :
    ∏ x, (plus V x).ofLp (T x) = (((√(Fintype.card (Table V) : ℝ))⁻¹ : ℝ) : ℂ) := by
  simp only [plus_apply, ← Complex.ofReal_prod, Fintype.card_pi, Nat.cast_prod,
    Finset.prod_inv_distrib]
  rw [Real.sqrt_prod _ fun _ _ => Nat.cast_nonneg _]

/-- The purified state at `(d, T)`: `ψ d · |Table|^{-1/2}`, the same for every table. -/
theorem allPlus_apply' (ψ : EuclideanSpace ℂ D) (d : D) (T : Table V) :
    (allPlus ψ).ofLp (d, T) = ψ.ofLp d * (((√(Fintype.card (Table V) : ℝ))⁻¹ : ℝ) : ℂ) := by
  rw [allPlus_apply, prod_plus_apply]

theorem slice_allPlus (ψ : EuclideanSpace ℂ D) (T : Table V) :
    slice (allPlus ψ) T = (((√(Fintype.card (Table V) : ℝ))⁻¹ : ℝ) : ℂ) • ψ := by
  ext d
  rw [slice_apply, allPlus_apply', PiLp.smul_apply, smul_eq_mul, mul_comm]

/-- Scaling by `|Table|^{-1/2}` divides the squared norm by `|Table|`. -/
private theorem norm_sq_smul_inv_sqrt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (u : F) :
    ‖(((√(Fintype.card (Table V) : ℝ))⁻¹ : ℝ) : ℂ) • u‖ ^ 2 =
      (Fintype.card (Table V) : ℝ)⁻¹ * ‖u‖ ^ 2 := by
  rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]

/-- The purified state has the norm of `ψ`. -/
theorem norm_allPlus [Fintype D] [Nonempty (Table V)] (ψ : EuclideanSpace ℂ D) :
    ‖allPlus (V := V) ψ‖ = ‖ψ‖ := by
  have h : ‖allPlus (V := V) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [norm_sq_eq_sum_slice]
    simp only [slice_allPlus, norm_sq_smul_inv_sqrt]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

variable [∀ x, DecidableEq (V x)] [Fintype D] [DecidableEq D]

/-- A weighted average over a uniform table equals the weighted sum over slices of
the purified state. The score may have either sign. If the table space is empty,
both sums vanish. -/
theorem sum_slice_ctrl_allPlus (K : Table V → Matrix D D ℂ)
    (f : Table V → ℝ) (ψ : EuclideanSpace ℂ D) :
    ∑ T, f T * ‖slice ((ctrl K).toEuclideanLin (allPlus ψ)) T‖ ^ 2 =
      (Fintype.card (Table V) : ℝ)⁻¹ * ∑ T, f T * ‖(K T).toEuclideanLin ψ‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [slice_ctrl, slice_allPlus, map_smul, norm_sq_smul_inv_sqrt]
  exact mul_left_comm _ _ _

end AllPlus

section Score

variable [Fintype X] [DecidableEq X] [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)]
  [Fintype D] [DecidableEq D]

/-- Scale the slice at each table `T` by `√(f T)`. The squared norm then weights that
slice by `f T` when the score is nonnegative. -/
@[expose]
noncomputable def scoreOp (f : Table V → ℝ) : Matrix (D × Table V) (D × Table V) ℂ :=
  ctrl fun T => ((√(f T) : ℝ) : ℂ) • (1 : Matrix D D ℂ)

/-- For a nonnegative score, `‖√F φ‖² = ∑ T, f T ‖φ(·, T)‖²`. -/
theorem norm_sq_scoreOp (f : Table V → ℝ) (hf : ∀ T, 0 ≤ f T)
    (φ : EuclideanSpace ℂ (D × Table V)) :
    ‖(scoreOp f).toEuclideanLin φ‖ ^ 2 = ∑ T, f T * ‖slice φ T‖ ^ 2 := by
  rw [norm_sq_eq_sum_slice]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [scoreOp, slice_ctrl, map_smul, Matrix.toLpLin_one, LinearMap.smul_apply,
    LinearMap.id_apply, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (hf T)]

/-- For nonnegative scores, a single squared norm on the purified space computes
the uniform average of `f T * ‖K T ψ‖²`. No unitarity assumption on `K T` is needed. -/
theorem norm_sq_scoreOp_mul_ctrl_allPlus
    (K : Table V → Matrix D D ℂ) (f : Table V → ℝ) (hf : ∀ T, 0 ≤ f T)
    (ψ : EuclideanSpace ℂ D) :
    ‖(scoreOp f * ctrl K).toEuclideanLin (allPlus ψ)‖ ^ 2 =
      (Fintype.card (Table V) : ℝ)⁻¹ * ∑ T, f T * ‖(K T).toEuclideanLin ψ‖ ^ 2 := by
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, norm_sq_scoreOp f hf,
    sum_slice_ctrl_allPlus]

end Score

end Cslib.Quantum.PurifiedOracle

namespace Cslib.Quantum.PurifiedOracle

open Matrix Finset Function TableRegister

open scoped Kronecker

section ProdOp

variable {X : Type*} [Fintype X] {V : X → Type*}

/-- The **product operator** `⊗_x M x` on the tables: its entry at `(T, T')` is
`∏ x, M x (T x) (T' x)`. -/
@[expose]
def prodOp (M : (x : X) → Matrix (V x) (V x) ℂ) : Matrix (Table V) (Table V) ℂ :=
  Matrix.of fun T T' => ∏ x, M x (T x) (T' x)

theorem prodOp_apply (M : (x : X) → Matrix (V x) (V x) ℂ) (T T' : Table V) :
    prodOp M T T' = ∏ x, M x (T x) (T' x) :=
  rfl

theorem conjTranspose_prodOp (M : (x : X) → Matrix (V x) (V x) ℂ) :
    (prodOp M)ᴴ = prodOp fun x => (M x)ᴴ := by
  ext T T'
  simp only [conjTranspose_apply, prodOp_apply, star_prod]

variable [DecidableEq X] [∀ x, Fintype (V x)]

theorem prodOp_mul (M N : (x : X) → Matrix (V x) (V x) ℂ) :
    prodOp M * prodOp N = prodOp fun x => M x * N x := by
  ext T T'
  simp only [Matrix.mul_apply, prodOp_apply]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

variable [∀ x, DecidableEq (V x)]

omit [DecidableEq X] [∀ x, Fintype (V x)] in
@[simp] theorem prodOp_one : prodOp (fun x => (1 : Matrix (V x) (V x) ℂ)) = 1 := by
  ext T T'
  rw [prodOp_apply, Matrix.one_apply]
  by_cases h : T = T'
  · subst h
    simp
  · rw [ite_eq_right h]
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ x) (Matrix.one_apply_ne hx)

omit [∀ x, Fintype (V x)] in
/-- An operator on one register is the product operator with the identity elsewhere. -/
theorem tableOp_eq_prodOp (x : X) (M : Matrix (V x) (V x) ℂ) :
    tableOp x M = prodOp (update (fun y => (1 : Matrix (V y) (V y) ℂ)) x M) := by
  ext T T'
  rw [tableOp_apply, prodOp_apply, Fintype.prod_eq_mul_prod_compl x, update_self]
  by_cases h : update T x (T' x) = T'
  · rw [ite_eq_left h, Finset.prod_eq_one, mul_one]
    intro y hy
    have hyx : y ≠ x := by simpa using hy
    rw [update_of_ne hyx, ← congrFun h y, update_of_ne hyx, Matrix.one_apply_eq]
  · rw [ite_eq_right h]
    obtain ⟨y, hyx, hy⟩ : ∃ y, y ≠ x ∧ T y ≠ T' y := by
      by_contra hc
      refine h (funext fun y => ?_)
      by_cases hyx : y = x
      · subst hyx
        rw [update_self]
      · rw [update_of_ne hyx]
        by_contra hy
        exact hc ⟨y, hyx, hy⟩
    rw [Finset.prod_eq_zero (i := y) (by simpa using hyx), mul_zero]
    rw [update_of_ne hyx, Matrix.one_apply_ne hy]

end ProdOp

end Cslib.Quantum.PurifiedOracle
