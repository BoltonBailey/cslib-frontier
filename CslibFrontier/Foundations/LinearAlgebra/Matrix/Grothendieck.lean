/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefClosure
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Foundations.Probability.Gaussian.Sheppard
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Grothendieck's inequality, Krivine's constant, and cut-norm equivalence

This file proves Grothendieck's inequality [Grothendieck1953] with Krivine's explicit constant
`K_Kriv = π / (2 * log (1 + √2))` [Krivine1979] and the Alon–Naor cut-norm equivalence
[AlonNaor2006, §3, Lemma 3.1]:

1. **Krivine's finite-dimensional sine-lift (`Cslib.ForMathlib.Matrix.exists_krivine_sine_lift`):**
   Setting `c = log (1 + √2)` (so `sinh c = 1`), the two entire functions
   `f₊(t) = (sinh (c * t) + sin (c * t)) / 2` and `f₋(t) = (sinh (c * t) - sin (c * t)) / 2`
   have nonnegative Taylor coefficients. Applying nonnegative power-series PSD closure
   (`Matrix.PosSemidef.of_hasSum_pow`) shows that `f₊` and `f₋` preserve
   positive semidefiniteness entrywise on any finite Gram matrix `G`. Factoring the resulting PSD
   matrices via the real spectral theorem yields finite-dimensional unit vectors `X i, Y j` in
   `EuclideanSpace ℝ ((m ⊕ n) ⊕ (m ⊕ n))` satisfying `⟪X i, Y j⟫ = sin (c * ⟪u i, v j⟫)` for any
   unit vectors `u i, v j` in an arbitrary real inner product space `H`.

2. **Grothendieck's inequality with Krivine's constant
   (`Cslib.ForMathlib.Matrix.grothendieck_inequality`):**
   Lifting general unit-ball vectors (`‖u i‖ ≤ 1`, `‖v j‖ ≤ 1`) to unit vectors in
   `WithLp 2 (WithLp 2 (H × ℝ) × ℝ)` via two orthogonal coordinates, applying the Krivine
   sine-lift, and rounding by a single standard Gaussian vector via Sheppard's exact formula
   (`ProbabilityTheory.measureReal_stdGaussian_zero_mem_uIoc_eq_arccos`) gives
   `|∑ i, ∑ j, A i j * ⟪u i, v j⟫| ≤ krivineConstant * inftyToOneNorm A`.

3. **Alon–Naor cut-norm equivalence (`Cslib.ForMathlib.Matrix.cutNorm_le_inftyToOneNorm`,
   `Cslib.ForMathlib.Matrix.inftyToOneNorm_le_four_mul_cutNorm`,
   `Cslib.ForMathlib.Matrix.abs_sum_inner_le_four_mul_krivineConstant_cutNorm`):**
   Every real matrix `A` satisfies `cutNorm A ≤ inftyToOneNorm A ≤ 4 * cutNorm A`, yielding the
   cut-norm SDP bound `|∑ i, ∑ j, A i j * ⟪u i, v j⟫| ≤ 4 * krivineConstant * cutNorm A`.

4. **CHSH lower bound (`Cslib.ForMathlib.Matrix.sqrt_two_le_of_grothendieck`,
   `Cslib.ForMathlib.Matrix.sqrt_two_le_krivineConstant`):** evaluating the `2 × 2` CHSH matrix
   `[[1, 1], [1, -1]]` with Tsirelson's optimal unit vectors [Cirelson1980] certifies that *every*
   valid Grothendieck constant `K` satisfies `√2 ≤ K` (and in particular `√2 ≤ krivineConstant`).

## Scope

* Real finite matrices `Matrix m n ℝ` and real inner product spaces `H`.
* Proves Krivine's explicit upper bound `π / (2 * log (1 + √2))` rather than the non-explicit
  Braverman–Makarychev–Makarychev–Naor strict improvement.

## Main definitions

* `Cslib.ForMathlib.Matrix.krivineConstant`: Krivine's constant `π / (2 * log (1 + √2))`.
* `Cslib.ForMathlib.Matrix.inftyToOneNorm`: the `ℓ∞ → ℓ₁` bilinear norm
  `max_{σ, τ ∈ {±1}} |∑ i, ∑ j, A i j σ i τ j|`.
* `Cslib.ForMathlib.Matrix.cutNorm`: the cut-norm `max_{S, T} |∑ i ∈ S, ∑ j ∈ T, A i j|`.

## Main results

* `Cslib.ForMathlib.Matrix.exists_krivine_sine_lift`: Krivine's finite-dimensional sine-lift for
  unit vectors.
* `Cslib.ForMathlib.Matrix.grothendieck_inequality`: Grothendieck's inequality with Krivine's
  constant for all unit-ball vectors in any real inner product space.
* `Cslib.ForMathlib.Matrix.cutNorm_le_inftyToOneNorm`,
  `Cslib.ForMathlib.Matrix.inftyToOneNorm_le_four_mul_cutNorm`: exact factor-4 equivalence between
  `cutNorm` and `inftyToOneNorm`.
* `Cslib.ForMathlib.Matrix.abs_sum_inner_le_four_mul_krivineConstant_cutNorm`: cut-norm
  Grothendieck bound.
* `Cslib.ForMathlib.Matrix.sqrt_two_le_of_grothendieck`,
  `Cslib.ForMathlib.Matrix.sqrt_two_le_krivineConstant`: universal CHSH lower bound `√2 ≤ K` for
  every valid Grothendieck constant (and hence `√2 ≤ krivineConstant`).

## References

* [A. Grothendieck, *Résumé de la théorie métrique des produits tensoriels
  topologiques*][Grothendieck1953]
* [J.-L. Krivine, *Constantes de Grothendieck et fonctions de type positif sur les
  sphères*][Krivine1979]
* [N. Alon and A. Naor, *Approximating the Cut-Norm via Grothendieck's Inequality*][AlonNaor2006]
* [W. F. Sheppard, *On the application of the theory of error to cases of normal distribution
  and normal correlation*][Sheppard1899]
* [B. S. Cirel'son, *Quantum generalizations of Bell's inequality*][Cirelson1980]
-/

public section

open Matrix

namespace Cslib.ForMathlib.Matrix

open Finset MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace Interval

/-! ### Krivine's constant and matrix bilinear norms -/

section Defs

/-- Krivine's constant `π / (2 * log (1 + √2))` [Krivine1979]. -/
noncomputable def krivineConstant : ℝ :=
  Real.pi / (2 * Real.log (1 + √2))

/-- Definitional formula for `krivineConstant`. -/
theorem krivineConstant_eq : krivineConstant = Real.pi / (2 * Real.log (1 + √2)) := by rfl

private theorem log_one_add_sqrt_two_pos : 0 < Real.log (1 + √2) :=
  Real.log_pos (by linarith [Real.sqrt_pos.mpr zero_lt_two])

private theorem log_one_add_sqrt_two_lt_pi_div_two : Real.log (1 + √2) < Real.pi / 2 := by
  linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + √2),
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3 / 2)).mpr (by norm_num : (2 : ℝ) < (3 / 2) ^ 2),
    Real.pi_gt_three]

private theorem sinh_log_one_add_sqrt_two : Real.sinh (Real.log (1 + √2)) = 1 := by
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (by positivity),
    inv_eq_of_mul_eq_one_right
      (by nlinarith [Real.mul_self_sqrt zero_le_two] : (1 + √2) * (√2 - 1) = 1)]
  ring

/-- Krivine's constant is strictly positive. -/
theorem krivineConstant_pos : 0 < krivineConstant :=
  div_pos Real.pi_pos (mul_pos zero_lt_two log_one_add_sqrt_two_pos)

/-- The `ℓ∞ → ℓ₁` bilinear norm of a real matrix:
`max_{σ ∈ {±1}^m, τ ∈ {±1}^n} |∑ i, ∑ j, A i j * σ i * τ j|`. -/
noncomputable def inftyToOneNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  sSup (Set.range fun p : (m → Bool) × (n → Bool) =>
    |∑ i, ∑ j, A i j * (if p.1 i then (1 : ℝ) else -1) * (if p.2 j then (1 : ℝ) else -1)|)

/-- The cut-norm of a real matrix [AlonNaor2006, §1]:
`max_{S ⊆ m, T ⊆ n} |∑ i ∈ S, ∑ j ∈ T, A i j|`. -/
noncomputable def cutNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  sSup (Set.range fun p : (m → Bool) × (n → Bool) =>
    |∑ i ∈ Finset.univ.filter (fun i => p.1 i = true),
      ∑ j ∈ Finset.univ.filter (fun j => p.2 j = true), A i j|)

/-- Every `±1`-valued bilinear evaluation is bounded by `inftyToOneNorm`. -/
theorem abs_sum_sign_le_inftyToOneNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (σ : m → Bool) (τ : n → Bool) :
    |∑ i, ∑ j, A i j * (if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1)| ≤
      inftyToOneNorm A :=
  le_csSup (Set.finite_range _).bddAbove ⟨(σ, τ), rfl⟩

/-- Characterization of upper bounds on `inftyToOneNorm`. -/
theorem inftyToOneNorm_le_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) {C : ℝ} :
    inftyToOneNorm A ≤ C ↔
      ∀ (σ : m → Bool) (τ : n → Bool),
        |∑ i, ∑ j, A i j * (if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1)| ≤ C :=
  ⟨fun h σ τ => (abs_sum_sign_le_inftyToOneNorm A σ τ).trans h,
    fun h => csSup_le (Set.range_nonempty _) (Set.forall_mem_range.2 fun ⟨σ, τ⟩ => h σ τ)⟩

/-- `inftyToOneNorm` is nonnegative. -/
theorem inftyToOneNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ inftyToOneNorm A :=
  (abs_nonneg _).trans (abs_sum_sign_le_inftyToOneNorm A (fun _ => false) (fun _ => false))

/-- Every submatrix sum is bounded in absolute value by `cutNorm`. -/
theorem abs_sum_le_cutNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (S : Finset m) (T : Finset n) :
    |∑ i ∈ S, ∑ j ∈ T, A i j| ≤ cutNorm A := by
  classical
  have hle : |∑ i ∈ Finset.univ.filter (fun i => decide (i ∈ S) = true),
      ∑ j ∈ Finset.univ.filter (fun j => decide (j ∈ T) = true), A i j| ≤ cutNorm A :=
    le_csSup (Set.finite_range _).bddAbove ⟨(fun i => decide (i ∈ S), fun j => decide (j ∈ T)), rfl⟩
  simpa [Finset.filter_mem_eq_inter] using hle

/-- Characterization of upper bounds on `cutNorm`. -/
theorem cutNorm_le_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) {C : ℝ} :
    cutNorm A ≤ C ↔ ∀ (S : Finset m) (T : Finset n), |∑ i ∈ S, ∑ j ∈ T, A i j| ≤ C :=
  ⟨fun h S T => (abs_sum_le_cutNorm A S T).trans h,
    fun h => csSup_le (Set.range_nonempty _) (Set.forall_mem_range.2 fun ⟨_, _⟩ => h _ _)⟩

/-- `cutNorm` is nonnegative. -/
theorem cutNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ cutNorm A :=
  (abs_nonneg _).trans (abs_sum_le_cutNorm A ∅ ∅)

end Defs

/-! ### Krivine's finite-dimensional sine-lift -/

section KrivineLift

/-- **Krivine's finite-dimensional sine-lift** [Krivine1979]: for any unit vectors `u i` (`i : m`)
and `v j` (`j : n`) in a real inner product space `H`, there exist unit vectors `X i, Y j` in
`EuclideanSpace ℝ ((m ⊕ n) ⊕ (m ⊕ n))` such that
`⟪X i, Y j⟫ = sin (log (1 + √2) * ⟪u i, v j⟫)` for all `i, j`. -/
theorem exists_krivine_sine_lift {m n : Type*} [Fintype m] [Fintype n]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : m → H) (v : n → H) (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) :
    ∃ (X : m → EuclideanSpace ℝ ((m ⊕ n) ⊕ (m ⊕ n)))
      (Y : n → EuclideanSpace ℝ ((m ⊕ n) ⊕ (m ⊕ n))),
      (∀ i, ‖X i‖ = 1) ∧ (∀ j, ‖Y j‖ = 1) ∧
      ∀ i j, ⟪X i, Y j⟫ = Real.sin (Real.log (1 + √2) * ⟪u i, v j⟫) := by
  classical
  set c : ℝ := Real.log (1 + √2)
  let G : Matrix (m ⊕ n) (m ⊕ n) ℝ := Matrix.gram ℝ (Sum.elim u v)
  let f (s t : ℝ) : ℝ := (Real.sinh (c * t) + s * Real.sin (c * t)) / 2
  have hpsd (s : ℝ) (hs : s = 1 ∨ s = -1) : (Matrix.of fun a b => f s (G a b)).PosSemidef :=
    (Matrix.posSemidef_gram ℝ _).of_hasSum_pow
      (a := fun k => ((1 + s * (-1 : ℝ) ^ k) / 2) * c ^ (2 * k + 1) / (2 * k + 1).factorial)
      (p := fun k => 2 * k + 1)
      (fun k => div_nonneg (mul_nonneg (div_nonneg (by
        rcases hs with rfl | rfl <;> rcases neg_one_pow_eq_or ℝ k with h | h <;> linarith)
        zero_le_two) (pow_nonneg log_one_add_sqrt_two_pos.le _)) (Nat.cast_nonneg _))
      fun a b => (((Real.hasSum_sinh (c * G a b)).add
        ((Real.hasSum_sin (c * G a b)).mul_left s)).div_const 2).congr_fun fun k => by
          simp only [mul_pow]; ring
  obtain ⟨wp, hwp⟩ := (hpsd 1 (Or.inl rfl)).exists_gram_vectors (Equiv.refl _)
  obtain ⟨wm, hwm⟩ := (hpsd (-1) (Or.inr rfl)).exists_gram_vectors (Equiv.refl _)
  let mkVec (a : m ⊕ n) (s : ℝ) : EuclideanSpace ℝ ((m ⊕ n) ⊕ (m ⊕ n)) :=
    WithLp.toLp 2 (Sum.elim (wp a).ofLp (s • (wm a).ofLp))
  have hinner (a b : m ⊕ n) (s t : ℝ) :
      ⟪mkVec a s, mkVec b t⟫ = ⟪wp a, wp b⟫ + s * t * ⟪wm a, wm b⟫ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
      Fintype.sum_sum_type, mkVec, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    sum_ring
  have hnorm (a : m ⊕ n) (s : ℝ) (hs : s * s = 1) : ‖mkVec a s‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
      hinner, hwp, hwm, hs, one_mul]
    simp only [Matrix.of_apply, show G a a = 1 by cases a <;> simp [G, hu, hv], f, mul_one]
    linarith [show Real.sinh c = 1 from sinh_log_one_add_sqrt_two]
  refine ⟨fun i => mkVec (.inl i) 1, fun j => mkVec (.inr j) (-1),
    fun i => hnorm _ 1 (mul_one 1), fun j => hnorm _ (-1) (by norm_num), fun i j => ?_⟩
  simp only [hinner, hwp, hwm, Matrix.of_apply, f, G, Matrix.gram_apply, Sum.elim_inl, Sum.elim_inr]
  ring

end KrivineLift

/-! ### Grothendieck's inequality via Sheppard Gaussian rounding -/

section Grothendieck

/-- Pointwise sign product of `⟪x, g⟫` and `⟪y, g⟫` written in terms of the threshold-crossing
indicator `0 ∈ Ι ⟪x, g⟫ ⟪y, g⟫`. -/
private theorem sign_mul_sign_eq_sub_two_indicator {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y g : E) :
    (if 0 ≤ ⟪x, g⟫ then (1 : ℝ) else -1) * (if 0 ≤ ⟪y, g⟫ then (1 : ℝ) else -1) =
      1 - 2 * {g : E | (0 : ℝ) ∈ Ι ⟪x, g⟫ ⟪y, g⟫}.indicator (fun _ => (1 : ℝ)) g := by
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_uIoc]
  split_ifs <;> grind

/-- Integrability of the Gaussian sign product `(if 0 ≤ ⟪x, g⟫ then 1 else -1) * ...`. -/
private theorem integrable_sign_mul_sign_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (x y : E) :
    Integrable (fun g : E =>
      (if 0 ≤ ⟪x, g⟫ then (1 : ℝ) else -1) * (if 0 ≤ ⟪y, g⟫ then (1 : ℝ) else -1))
      (stdGaussian E) := by
  simp_rw [sign_mul_sign_eq_sub_two_indicator x y]
  exact (integrable_const _).sub (((integrable_const _).indicator
    (measurableSet_setOf_mem_uIoc (by fun_prop) (by fun_prop) 0)).const_mul 2)

/-- Expectation form of Sheppard's formula: for unit vectors `x, y` in a finite-dimensional real
inner product space `E`, the sign correlation of `⟪x, g⟫` and `⟪y, g⟫` under `stdGaussian E`
equals `(2 / π) * arcsin ⟪x, y⟫`. -/
private theorem integral_sign_mul_sign_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∫ g : E, (if 0 ≤ ⟪x, g⟫ then (1 : ℝ) else -1) * (if 0 ≤ ⟪y, g⟫ then (1 : ℝ) else -1)
      ∂stdGaussian E = (2 / Real.pi) * Real.arcsin ⟪x, y⟫ := by
  have hS : MeasurableSet {g : E | (0 : ℝ) ∈ Ι ⟪x, g⟫ ⟪y, g⟫} :=
    measurableSet_setOf_mem_uIoc (by fun_prop) (by fun_prop) 0
  simp_rw [sign_mul_sign_eq_sub_two_indicator x y]
  rw [integral_sub (integrable_const 1) (((integrable_const _).indicator hS).const_mul 2),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_indicator_const _ hS,
    smul_eq_mul, mul_one, measureReal_stdGaussian_zero_mem_uIoc_eq_arccos hx hy,
    Real.arccos_eq_pi_div_two_sub_arcsin]
  field_simp [Real.pi_ne_zero]
  ring

/-- Grothendieck's inequality for unit vectors, via Krivine's sine-lift and Sheppard's formula. -/
private theorem grothendieck_inequality_unit {m n : Type*} [Fintype m] [Fintype n]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : Matrix m n ℝ) (u : m → H) (v : n → H) (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) :
    |∑ i, ∑ j, A i j * ⟪u i, v j⟫| ≤ krivineConstant * inftyToOneNorm A := by
  classical
  obtain ⟨X, Y, hX, hY, hXY⟩ := exists_krivine_sine_lift u v hu hv
  set c : ℝ := Real.log (1 + √2)
  let s (g : EuclideanSpace ℝ ((m ⊕ n) ⊕ (m ⊕ n))) (i : m) (j : n) : ℝ :=
    A i j * ((if 0 ≤ ⟪X i, g⟫ then 1 else -1) * (if 0 ≤ ⟪Y j, g⟫ then 1 else -1))
  have hinteg (i : m) (j : n) : Integrable (fun g => s g i j) (stdGaussian _) :=
    (integrable_sign_mul_sign_stdGaussian (X i) (Y j)).const_mul (A i j)
  have hshep (i : m) (j : n) :
      ∫ g, s g i j ∂stdGaussian _ = (2 * c / Real.pi) * (A i j * ⟪u i, v j⟫) := by
    have hle : |⟪u i, v j⟫| ≤ 1 := by simpa [hu i, hv j] using abs_real_inner_le_norm (u i) (v j)
    rw [integral_const_mul, integral_sign_mul_sign_stdGaussian (hX i) (hY j), hXY i j,
      Real.arcsin_sin
        (by nlinarith [(abs_le.mp hle).1, log_one_add_sqrt_two_pos,
          log_one_add_sqrt_two_lt_pi_div_two])
        (by nlinarith [(abs_le.mp hle).2, log_one_add_sqrt_two_pos,
          log_one_add_sqrt_two_lt_pi_div_two])]
    ring
  have hle : |∫ g, ∑ i, ∑ j, s g i j ∂stdGaussian _| ≤ inftyToOneNorm A := by
    refine abs_integral_le_integral_abs.trans ((integral_mono
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hinteg i j).abs
      (integrable_const _) fun g => by
        simpa only [s, mul_assoc, decide_eq_true_eq] using abs_sum_sign_le_inftyToOneNorm A
          (fun i => decide (0 ≤ ⟪X i, g⟫)) (fun j => decide (0 ≤ ⟪Y j, g⟫))).trans_eq ?_)
    rw [integral_const, probReal_univ, one_smul]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hinteg i j] at hle
  simp_rw [integral_finsetSum _ fun j _ => hinteg _ j, hshep, ← Finset.mul_sum] at hle
  have hpos : 0 < 2 * c / Real.pi := div_pos (mul_pos two_pos log_one_add_sqrt_two_pos) Real.pi_pos
  rw [krivineConstant_eq, ← inv_div, le_inv_mul_iff₀ hpos]
  rwa [abs_mul, abs_of_pos hpos] at hle

/-- **Grothendieck's inequality with Krivine's constant** [Grothendieck1953] [Krivine1979]:
for any finite real matrix `A : Matrix m n ℝ`, any real inner product space `H`, and any vectors
`u : m → H` and `v : n → H` in the closed unit ball (`‖u i‖ ≤ 1`, `‖v j‖ ≤ 1`),
`|∑ i, ∑ j, A i j * ⟪u i, v j⟫| ≤ krivineConstant * inftyToOneNorm A`. -/
theorem grothendieck_inequality {m n : Type*} [Fintype m] [Fintype n]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : Matrix m n ℝ) (u : m → H) (v : n → H) (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    |∑ i, ∑ j, A i j * ⟪u i, v j⟫| ≤ krivineConstant * inftyToOneNorm A := by
  let H' := WithLp 2 (WithLp 2 (H × ℝ) × ℝ)
  let lift (x : H) (a b : ℝ) : H' := WithLp.toLp 2 (WithLp.toLp 2 (x, a), b)
  have hnorm (x : H) (hx : ‖x‖ ≤ 1) (s : Bool) :
      ‖lift x (if s then √(1 - ‖x‖ ^ 2) else 0) (if s then 0 else √(1 - ‖x‖ ^ 2))‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    cases s <;>
      simp [lift, Real.sq_sqrt (sub_nonneg.mpr (by nlinarith [norm_nonneg x] : ‖x‖ ^ 2 ≤ 1))]
  have hinner (i : m) (j : n) :
      ⟪lift (u i) √(1 - ‖u i‖ ^ 2) 0, lift (v j) 0 √(1 - ‖v j‖ ^ 2)⟫ = ⟪u i, v j⟫ := by
    dsimp only [lift]
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp
  simp_rw [← hinner]
  exact grothendieck_inequality_unit A _ _
    (fun i => by simpa using hnorm (u i) (hu i) true)
    (fun j => by simpa using hnorm (v j) (hv j) false)

end Grothendieck

/-! ### Alon–Naor cut-norm equivalence and CHSH lower bound -/

section CutNorm

/-- **Lower cut-norm comparison** [AlonNaor2006, §3, Lemma 3.1]:
`cutNorm A ≤ inftyToOneNorm A`. -/
theorem cutNorm_le_inftyToOneNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    cutNorm A ≤ inftyToOneNorm A := by
  classical
  refine (cutNorm_le_iff A).2 fun S T => ?_
  let σ (i : m) := decide (i ∈ S)
  let τ (j : n) := decide (j ∈ T)
  let t : m → Bool := fun _ => true
  let u : n → Bool := fun _ => true
  let f (a : m → Bool) (b : n → Bool) :=
    ∑ i, ∑ j, A i j * (if a i then (1 : ℝ) else -1) * (if b j then (1 : ℝ) else -1)
  have hsum : 4 * ∑ i ∈ S, ∑ j ∈ T, A i j = f t u + f t τ + f σ u + f σ τ := by
    rw [← Finset.univ_inter S, ← Finset.sum_ite_mem, Finset.mul_sum]
    simp only [f, t, u, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.univ_inter T, ← Finset.sum_ite_mem]
    by_cases hi : i ∈ S <;> simp only [hi, σ, ↓reduceIte, decide_true, decide_false,
      Bool.false_eq_true, Finset.mul_sum, mul_zero]
    · exact Finset.sum_congr rfl fun j _ => by by_cases hj : j ∈ T <;>
        simp only [τ, hj, ↓reduceIte, decide_true, decide_false, Bool.false_eq_true] <;> ring
    · exact (Finset.sum_eq_zero fun j _ => by by_cases hj : j ∈ T <;> simp [τ, hj]).symm
  have hb (a b) : -inftyToOneNorm A ≤ f a b ∧ f a b ≤ inftyToOneNorm A :=
    abs_le.mp (abs_sum_sign_le_inftyToOneNorm A a b)
  exact abs_le.mpr ⟨by linarith [(hb t u).1, (hb t τ).1, (hb σ u).1, (hb σ τ).1],
    by linarith [(hb t u).2, (hb t τ).2, (hb σ u).2, (hb σ τ).2]⟩

/-- **Upper cut-norm comparison** [AlonNaor2006, §3, Lemma 3.1]:
`inftyToOneNorm A ≤ 4 * cutNorm A`. -/
theorem inftyToOneNorm_le_four_mul_cutNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : inftyToOneNorm A ≤ 4 * cutNorm A := by
  refine (inftyToOneNorm_le_iff A).2 fun σ τ => ?_
  let S (b : Bool) := Finset.univ.filter (σ · = b)
  let T (b : Bool) := Finset.univ.filter (τ · = b)
  have hsplit : ∑ i, ∑ j, A i j * (if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1) =
      (∑ i ∈ S true, ∑ j ∈ T true, A i j) - (∑ i ∈ S true, ∑ j ∈ T false, A i j) -
      (∑ i ∈ S false, ∑ j ∈ T true, A i j) + (∑ i ∈ S false, ∑ j ∈ T false, A i j) := by
    simp only [S, T, Finset.sum_filter, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases σ i <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, sub_zero, zero_sub,
      add_zero, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib] <;>
      exact Finset.sum_congr rfl fun j _ => by cases τ j <;> simp
  have hb (a b : Bool) := abs_le.mp (abs_sum_le_cutNorm A (S a) (T b))
  exact abs_le.mpr
    ⟨by linarith [(hb true true).1, (hb true false).2, (hb false true).2, (hb false false).1],
     by linarith [(hb true true).2, (hb true false).1, (hb false true).1, (hb false false).2]⟩

/-- **Cut-norm Grothendieck SDP bound** [AlonNaor2006, §3–§4]: for any finite real matrix `A` and
unit-ball vectors `u i, v j` in any real inner product space `H`,
`|∑ i, ∑ j, A i j * ⟪u i, v j⟫| ≤ 4 * krivineConstant * cutNorm A`. -/
theorem abs_sum_inner_le_four_mul_krivineConstant_cutNorm {m n : Type*} [Fintype m] [Fintype n]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : Matrix m n ℝ) (u : m → H) (v : n → H) (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    |∑ i, ∑ j, A i j * ⟪u i, v j⟫| ≤ 4 * krivineConstant * cutNorm A := by
  nlinarith [grothendieck_inequality A u v hu hv, inftyToOneNorm_le_four_mul_cutNorm A,
    krivineConstant_pos]

/-- **Universal CHSH lower bound on the real Grothendieck constant** [Cirelson1980] [Krivine1979]:
evaluating the `2 × 2` CHSH matrix `[[1, 1], [1, -1]]` with Tsirelson's optimal unit vectors shows
that any constant `K : ℝ` valid for Grothendieck's inequality on `2 × 2` real matrices in
`EuclideanSpace ℝ (Fin 2)` satisfies `√2 ≤ K`. -/
theorem sqrt_two_le_of_grothendieck {K : ℝ}
    (hK : ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      (∀ i, ‖u i‖ ≤ 1) → (∀ j, ‖v j‖ ≤ 1) →
      |∑ i, ∑ j, A i j * ⟪u i, v j⟫| ≤ K * inftyToOneNorm A) :
    √2 ≤ K := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
  let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1] ]
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![(√2)⁻¹, (√2)⁻¹], WithLp.toLp 2 ![(√2)⁻¹, -(√2)⁻¹] ]
  have hval : ∑ i, ∑ j, A i j * ⟪u i, v j⟫ = 2 * √2 := by
    simp only [Fin.sum_univ_two, A, u, v, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    field_simp
    nlinarith [Real.sq_sqrt zero_le_two]
  have hnorm_le : inftyToOneNorm A ≤ 2 := (inftyToOneNorm_le_iff A).2 fun σ τ => by
    cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : τ 0 <;> cases h3 : τ 1 <;>
      norm_num [Fin.sum_univ_two, A, h0, h1, h2, h3]
  have hG := hK A u v
    (fun i => by fin_cases i <;> simp [u, EuclideanSpace.norm_eq, Fin.sum_univ_two])
    (fun j => by fin_cases j <;> norm_num [v, EuclideanSpace.norm_eq, Fin.sum_univ_two, inv_pow])
  rw [hval, abs_of_pos (by positivity)] at hG
  have hK0 : 0 ≤ K := by nlinarith [Real.sqrt_pos.mpr zero_lt_two, inftyToOneNorm_nonneg A]
  nlinarith

/-- **CHSH lower bound on Krivine's constant** [Cirelson1980] [Krivine1979]: specializing
`sqrt_two_le_of_grothendieck` to `grothendieck_inequality` certifies `√2 ≤ krivineConstant`. -/
theorem sqrt_two_le_krivineConstant : √2 ≤ krivineConstant :=
  sqrt_two_le_of_grothendieck fun A u v hu hv => grothendieck_inequality A u v hu hv

end CutNorm

end Cslib.ForMathlib.Matrix
