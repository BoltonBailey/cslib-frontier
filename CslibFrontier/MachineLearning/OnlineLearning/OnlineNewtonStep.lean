/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.EllipticalPotential
public import CslibFrontier.MachineLearning.OnlineLearning.ExpConcave
public import CslibFrontier.MachineLearning.OnlineLearning.OnlineMirrorDescent
public import Mathlib.Order.Filter.Extr
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Newton Step for exp-concave losses

*Online Newton Step* (`ons`) [HazanAgarwalKale2007, Hazan2022] on a nonempty closed convex set
`K ⊆ EuclideanSpace ℝ (Fin d)` maintains the regularized gradient outer-product matrix
`A 0 = ε • 1`, `A (t + 1) = A t + vecMulVec g_t g_t` (with `g_t = grad t (x t)`), takes the
preconditioned Newton step `x t - (1 / β) • A (t + 1)⁻¹ g_t`, and projects back onto `K` under the
Mahalanobis norm induced by `A (t + 1)` (`mahalanobisProj`). Because `A (t + 1)` is positive
definite (`onsGram_posDef`), conjugating `Cslib.metricProjection` by the symmetric square root
`CFC.sqrt A` constructs `mahalanobisProj` directly with existence, uniqueness
(`mahalanobisProj_eq_iff_isMinOn`), the generalized Pythagorean inequality
(`mahalanobisProj_pythagorean`), and the adaptive OMD optimality condition
(`isAdaptiveOMDStep_mahalanobisProj`).

Exp-concavity and its directional quadratic lower bound live in
`CslibFrontier.MachineLearning.OnlineLearning.ExpConcave`, and the elliptical potential /
log-determinant lemma lives in `CslibFrontier.MachineLearning.OnlineLearning.EllipticalPotential`
(both re-exported here). Applying the master adaptive local-norm OMD inequality with directional
curvature (`omd_adaptive_regret_le`) to `ψ t z = (β / 2) * mahalanobisSq (A (t + 1)) z` and
`μ t u x = (β / 2) * ⟪g t, u - x⟫ ^ 2` cancels the inter-round potential drift identically against
the exp-concavity curvature term, and combining the dual-norm sum with
`elliptical_potential_le` yields:

* `ons_regret_le`: exact closed-form regret bound
  `(β * ε / 2) * D ^ 2 + (d / (2 * β)) * log (1 + T * G ^ 2 / (d * ε))` for `0 < d` and `T : ℕ`.
* `ons_regret_le_log`: for `β = (1 / 2) * min (1 / (4 * G * D)) α` and `ε = 1 / (β ^ 2 * D ^ 2)`,
  regret at most `5 * (1 / α + G * D) * d * log (T + 1)` for all `d, T : ℕ`.

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.OCO.mahalanobisSq`,
  `Cslib.MachineLearning.OnlineLearning.OCO.mahalanobisProj`: Mahalanobis squared norm and
  generalized projection onto `K`.
* `Cslib.MachineLearning.OnlineLearning.OCO.ONSState`,
  `Cslib.MachineLearning.OnlineLearning.OCO.onsState`,
  `Cslib.MachineLearning.OnlineLearning.OCO.ons`,
  `Cslib.MachineLearning.OnlineLearning.OCO.onsGram`: Online Newton Step algorithm.

## Main results

* `Cslib.MachineLearning.OnlineLearning.OCO.mahalanobisProj_mem`,
  `Cslib.MachineLearning.OnlineLearning.OCO.mahalanobisProj_isMinOn`,
  `Cslib.MachineLearning.OnlineLearning.OCO.mahalanobisProj_eq_iff_isMinOn`,
  `Cslib.MachineLearning.OnlineLearning.OCO.mahalanobisProj_pythagorean`,
  `Cslib.MachineLearning.OnlineLearning.OCO.isAdaptiveOMDStep_mahalanobisProj`: existence,
  uniqueness, Pythagorean inequality, and adaptive OMD optimality for Mahalanobis projections.
* `Cslib.MachineLearning.OnlineLearning.OCO.ons_regret_le`,
  `Cslib.MachineLearning.OnlineLearning.OCO.ons_regret_le_log`: logarithmic `O((d / α) log T)`
  regret bounds for Online Newton Step.

## References

Exact section, lemma, and theorem numbers in the sources below are unverified against primary PDFs.

* [E. Hazan, *Introduction to Online Convex Optimization*, 2nd ed.][Hazan2022] (locators unverified)
* [E. Hazan, A. Agarwal, S. Kale, *Logarithmic Regret Algorithms for Online Convex
  Optimization*][HazanAgarwalKale2007] (locators unverified)
-/

public section

open Finset Matrix Real Set
open scoped RealInnerProductSpace

namespace Cslib.MachineLearning.OnlineLearning.OCO

/-! ### Mahalanobis quadratic form and generalized projection -/

section Mahalanobis

variable {d : ℕ}

/-- The Mahalanobis squared norm `vᵀ A v` on `EuclideanSpace ℝ (Fin d)` induced by a matrix
`A : Matrix (Fin d) (Fin d) ℝ`. -/
@[expose] def mahalanobisSq (A : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)

theorem mahalanobisSq_nonneg {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ mahalanobisSq A v := by
  simpa only [mahalanobisSq, star_trivial] using hA.dotProduct_mulVec_nonneg v.ofLp

theorem mahalanobisSq_smul_one (ε : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    mahalanobisSq (ε • (1 : Matrix (Fin d) (Fin d) ℝ)) v = ε * ‖v‖ ^ 2 := by
  simp only [mahalanobisSq, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

theorem mahalanobisSq_add (A B : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    mahalanobisSq (A + B) v = mahalanobisSq A v + mahalanobisSq B v := by
  simp only [mahalanobisSq, add_mulVec, dotProduct_add]

theorem mahalanobisSq_vecMulVec (g v : EuclideanSpace ℝ (Fin d)) :
    mahalanobisSq (vecMulVec g.ofLp g.ofLp) v = ⟪g, v⟫ ^ 2 := by
  simp only [mahalanobisSq, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm g.ofLp v.ofLp, sq]

open scoped MatrixOrder in
private theorem sqrt_symm_mul_det {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A)ᵀ = CFC.sqrt A ∧ CFC.sqrt A * CFC.sqrt A = A ∧ (CFC.sqrt A).det ≠ 0 :=
  ⟨hA.isStrictlyPositive.sqrt.posDef.isHermitian.isSymm.eq,
    CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg, hA.isStrictlyPositive.sqrt.posDef.det_pos.ne'⟩

open scoped MatrixOrder in
/-- The symmetric positive-definite square root `CFC.sqrt A` as a continuous linear equivalence on
`EuclideanSpace ℝ (Fin d)`. -/
private noncomputable def sqrtEquiv {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := (CFC.sqrt A).toEuclideanLin
      invFun := (CFC.sqrt A)⁻¹.toEuclideanLin
      left_inv := fun v => PiLp.ext fun i => by
        change ((CFC.sqrt A)⁻¹ *ᵥ (CFC.sqrt A *ᵥ v.ofLp)) i = v.ofLp i
        rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (sqrt_symm_mul_det hA).2.2),
          one_mulVec]
      right_inv := fun v => PiLp.ext fun i => by
        change (CFC.sqrt A *ᵥ ((CFC.sqrt A)⁻¹ *ᵥ v.ofLp)) i = v.ofLp i
        rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (sqrt_symm_mul_det hA).2.2),
          one_mulVec] }

private theorem dotProduct_mulVec_symm_mul {M₁ M₂ : Matrix (Fin d) (Fin d) ℝ}
    (hM₁ : M₁ᵀ = M₁) (u v : Fin d → ℝ) :
    (M₁ *ᵥ u) ⬝ᵥ (M₂ *ᵥ v) = u ⬝ᵥ ((M₁ * M₂) *ᵥ v) := by
  rw [← vecMul_transpose, hM₁, ← dotProduct_mulVec, mulVec_mulVec]

open scoped MatrixOrder in
private theorem inner_sqrtEquiv {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪A.toEuclideanLin u, v⟫ = ⟪sqrtEquiv hA u, sqrtEquiv hA v⟫ := by
  obtain ⟨hST, hSS, _⟩ := sqrt_symm_mul_det hA
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change v.ofLp ⬝ᵥ (A *ᵥ u.ofLp) = (CFC.sqrt A *ᵥ v.ofLp) ⬝ᵥ (CFC.sqrt A *ᵥ u.ofLp)
  rw [dotProduct_mulVec_symm_mul hST, hSS]

open scoped MatrixOrder in
private theorem norm_sq_sqrtEquiv {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖sqrtEquiv hA v‖ ^ 2 = mahalanobisSq A v := by
  rw [← real_inner_self_eq_norm_sq, ← inner_sqrtEquiv hA,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rfl

open scoped MatrixOrder in
private theorem norm_sq_sqrtEquiv_symm {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (a : EuclideanSpace ℝ (Fin d)) :
    ‖(sqrtEquiv hA).symm a‖ ^ 2 = a.ofLp ⬝ᵥ (A⁻¹ *ᵥ a.ofLp) := by
  obtain ⟨hST, hSS, _⟩ := sqrt_symm_mul_det hA
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change ((CFC.sqrt A)⁻¹ *ᵥ a.ofLp) ⬝ᵥ ((CFC.sqrt A)⁻¹ *ᵥ a.ofLp) = a.ofLp ⬝ᵥ (A⁻¹ *ᵥ a.ofLp)
  rw [dotProduct_mulVec_symm_mul (by rw [Matrix.transpose_nonsing_inv, hST]),
    ← Matrix.mul_inv_rev, hSS]

open scoped MatrixOrder in
private theorem inner_sqrtEquiv_symm {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (a b : EuclideanSpace ℝ (Fin d)) :
    ⟪a, b⟫ = ⟪(sqrtEquiv hA).symm a, sqrtEquiv hA b⟫ := by
  obtain ⟨hST, _, hSdet⟩ := sqrt_symm_mul_det hA
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change b.ofLp ⬝ᵥ a.ofLp = (CFC.sqrt A *ᵥ b.ofLp) ⬝ᵥ ((CFC.sqrt A)⁻¹ *ᵥ a.ofLp)
  rw [dotProduct_mulVec_symm_mul hST, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hSdet), one_mulVec]

private theorem bregmanDiv_mahalanobis {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (β : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    bregmanDiv (fun z => β / 2 * mahalanobisSq A z) (fun z => β • A.toEuclideanLin z) u v =
      β / 2 * mahalanobisSq A (u - v) := by
  rw [show (fun z => β / 2 * mahalanobisSq A z) =
        fun z => β * (‖(sqrtEquiv hA).toLinearMap z‖ ^ 2 / 2) from
      funext fun z => by
        change β / 2 * mahalanobisSq A z = β * (‖sqrtEquiv hA z‖ ^ 2 / 2)
        rw [norm_sq_sqrtEquiv hA]
        ring,
    bregmanDiv_smul,
    bregmanDiv_sq_norm_comp_half (sqrtEquiv hA).toLinearMap A.toEuclideanLin (inner_sqrtEquiv hA)]
  change β * (‖sqrtEquiv hA (u - v)‖ ^ 2 / 2) = _
  rw [norm_sq_sqrtEquiv hA]
  ring

/-- **Mahalanobis projection** onto `K ⊆ EuclideanSpace ℝ (Fin d)` with respect to a matrix `A`:
when `A` is positive definite and `K` is nonempty, closed, and convex, this is the unique minimizer
of `z ↦ (z - y)ᵀ A (z - y)` over `K`, obtained by conjugating `Cslib.metricProjection` by
`CFC.sqrt A`. -/
noncomputable def mahalanobisProj (K : Set (EuclideanSpace ℝ (Fin d)))
    (A : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  open Classical in
  if hA : A.PosDef then
    (sqrtEquiv hA).symm (Cslib.metricProjection ((sqrtEquiv hA) '' K) (sqrtEquiv hA y))
  else y

private theorem image_sqrtEquiv_props {K : Set (EuclideanSpace ℝ (Fin d))}
    (hne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    ((sqrtEquiv hA) '' K).Nonempty ∧ IsComplete ((sqrtEquiv hA) '' K) ∧
      Convex ℝ ((sqrtEquiv hA) '' K) :=
  ⟨hne.image _, (sqrtEquiv hA).toEquiv.image_eq_preimage_symm K ▸
    (hcl.preimage (sqrtEquiv hA).symm.continuous).isComplete,
    hK.linear_image (sqrtEquiv hA).toLinearMap⟩

theorem mahalanobisProj_mem {K : Set (EuclideanSpace ℝ (Fin d))}
    (hne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (y : EuclideanSpace ℝ (Fin d)) :
    mahalanobisProj K A y ∈ K := by
  obtain ⟨hne', hc', hK'⟩ := image_sqrtEquiv_props hne hcl hK hA
  simp only [mahalanobisProj, hA, ↓reduceDIte]
  obtain ⟨z, hzK, hz⟩ := Cslib.metricProjection_mem hne' hc' hK' (sqrtEquiv hA y)
  simpa only [← hz, ContinuousLinearEquiv.symm_apply_apply] using hzK

/-- **Existence and uniqueness of the Mahalanobis projection**: for positive definite `A` and
nonempty closed convex `K`, a point `x ∈ K` equals `mahalanobisProj K A y` iff it minimizes
`z ↦ mahalanobisSq A (z - y)` over `K`. -/
theorem mahalanobisProj_eq_iff_isMinOn {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcl : IsClosed K) (hK : Convex ℝ K) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    {y x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K) :
    mahalanobisProj K A y = x ↔ IsMinOn (fun z => mahalanobisSq A (z - y)) K x := by
  obtain ⟨_, hc', hK'⟩ := image_sqrtEquiv_props ⟨x, hx⟩ hcl hK hA
  have hneg (v : EuclideanSpace ℝ (Fin d)) :
      mahalanobisSq A (y - v) = mahalanobisSq A (v - y) := by
    simp only [mahalanobisSq, show (y - v).ofLp = -(v - y).ofLp from congrArg WithLp.ofLp
      (neg_sub v y).symm, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  simp only [mahalanobisProj, hA, ↓reduceDIte, ContinuousLinearEquiv.symm_apply_eq,
    Cslib.metricProjection_eq_iff_forall_norm_le hc' hK' (Set.mem_image_of_mem _ hx),
    Set.forall_mem_image, ← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
    ← map_sub, norm_sq_sqrtEquiv hA, hneg]
  rfl

/-- `mahalanobisProj K A y` minimizes `z ↦ (z - y)ᵀ A (z - y)` over `K`. -/
theorem mahalanobisProj_isMinOn {K : Set (EuclideanSpace ℝ (Fin d))}
    (hne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (y : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (fun z => mahalanobisSq A (z - y)) K (mahalanobisProj K A y) :=
  (mahalanobisProj_eq_iff_isMinOn hcl hK hA (mahalanobisProj_mem hne hcl hK hA y)).mp rfl

/-- **Generalized Pythagorean inequality for Mahalanobis projection**: for positive definite `A`
and `u ∈ K`, `(mahalanobisProj K A y - u)ᵀ A (mahalanobisProj K A y - u) ≤ (y - u)ᵀ A (y - u)`. -/
theorem mahalanobisProj_pythagorean {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcl : IsClosed K) (hK : Convex ℝ K) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (y : EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ K) :
    mahalanobisSq A (mahalanobisProj K A y - u) ≤ mahalanobisSq A (y - u) := by
  obtain ⟨_, hc', hK'⟩ := image_sqrtEquiv_props ⟨u, hu⟩ hcl hK hA
  have hsq := pow_le_pow_left₀ (norm_nonneg _)
    (Cslib.norm_metricProjection_sub_le hc' hK' (sqrtEquiv hA y) (Set.mem_image_of_mem _ hu)) 2
  have hp : sqrtEquiv hA (mahalanobisProj K A y) =
      Cslib.metricProjection ((sqrtEquiv hA) '' K) (sqrtEquiv hA y) := by
    simp only [mahalanobisProj, hA, ↓reduceDIte, ContinuousLinearEquiv.apply_symm_apply]
  rwa [← hp, ← map_sub, norm_sq_sqrtEquiv hA, ← map_sub, norm_sq_sqrtEquiv hA] at hsq

/-- **Adaptive OMD optimality for Mahalanobis projection**: for positive definite `A`, `β > 0`,
and nonempty closed convex `K`, the Mahalanobis-projected Newton step satisfies
`IsAdaptiveOMDStep` for the mirror gradient `z ↦ β • A z`. -/
theorem isAdaptiveOMDStep_mahalanobisProj {K : Set (EuclideanSpace ℝ (Fin d))}
    (hne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {β : ℝ} (hβ : 0 < β)
    (g x : EuclideanSpace ℝ (Fin d)) :
    IsAdaptiveOMDStep K (fun z => β • A.toEuclideanLin z) g x
      (mahalanobisProj K A (x - (1 / β) • A⁻¹.toEuclideanLin g)) := by
  simpa only [mahalanobisProj, hA, ↓reduceDIte, one_div_one_div] using
    IsOMDStep.toAdaptive (div_pos one_pos hβ)
      (isAdaptiveOMDStep_conjMetricProjection hne hcl.isComplete hK (sqrtEquiv hA)
        A.toEuclideanLin (inner_sqrtEquiv hA) (g := (1 / β) • g) (x := x)
        (y := x - (1 / β) • A⁻¹.toEuclideanLin g) (PiLp.ext fun i => by
          change (A *ᵥ (x.ofLp - (1 / β) • (A⁻¹ *ᵥ g.ofLp))) i =
            (A *ᵥ x.ofLp - (1 / β) • g.ofLp) i
          rw [mulVec_sub, mulVec_smul, mulVec_mulVec,
            mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]))

end Mahalanobis

/-! ### Online Newton Step algorithm and logarithmic regret bounds -/

section ONS

variable {d : ℕ}

/-- State of Online Newton Step: current iterate `point` and accumulated regularized outer-product
matrix `gram = ε • 1 + ∑ s < t, g_s g_sᵀ`. -/
structure ONSState (d : ℕ) where
  /-- Current decision point in `EuclideanSpace ℝ (Fin d)`. -/
  point : EuclideanSpace ℝ (Fin d)
  /-- Regularized gradient outer-product matrix `A t`. -/
  gram : Matrix (Fin d) (Fin d) ℝ

/-- Causal state sequence of **Online Newton Step** (ONS) [HazanAgarwalKale2007, Hazan2022] on
`K ⊆ EuclideanSpace ℝ (Fin d)` with subgradient oracle `grad`, curvature parameter `β`,
regularization `ε`, and starting point `x₀`. -/
noncomputable def onsState (K : Set (EuclideanSpace ℝ (Fin d)))
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : ℕ → ONSState d
  | 0 => ⟨x₀, ε • (1 : Matrix (Fin d) (Fin d) ℝ)⟩
  | t + 1 =>
    let st := onsState K grad β ε x₀ t
    let g := grad t st.point
    let A' := st.gram + vecMulVec g.ofLp g.ofLp
    let y := st.point - (1 / β) • A'⁻¹.toEuclideanLin g
    ⟨mahalanobisProj K A' y, A'⟩

/-- Iterate sequence of Online Newton Step. -/
noncomputable def ons (K : Set (EuclideanSpace ℝ (Fin d)))
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (onsState K grad β ε x₀ t).point

/-- Accumulated matrix `A t = ε • 1 + ∑ s < t, g_s g_sᵀ` of Online Newton Step. -/
noncomputable def onsGram (K : Set (EuclideanSpace ℝ (Fin d)))
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (onsState K grad β ε x₀ t).gram

@[simp] theorem ons_zero (K : Set (EuclideanSpace ℝ (Fin d)))
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ons K grad β ε x₀ 0 = x₀ := by rfl

@[simp] theorem onsGram_zero (K : Set (EuclideanSpace ℝ (Fin d)))
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    onsGram K grad β ε x₀ 0 = ε • (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl

theorem onsGram_succ (K : Set (EuclideanSpace ℝ (Fin d)))
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    onsGram K grad β ε x₀ (t + 1) =
      onsGram K grad β ε x₀ t +
        vecMulVec (grad t (ons K grad β ε x₀ t)).ofLp (grad t (ons K grad β ε x₀ t)).ofLp := by
  rfl

theorem ons_succ (K : Set (EuclideanSpace ℝ (Fin d)))
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ons K grad β ε x₀ (t + 1) =
      mahalanobisProj K (onsGram K grad β ε x₀ (t + 1))
        (ons K grad β ε x₀ t -
          (1 / β) • (onsGram K grad β ε x₀ (t + 1))⁻¹.toEuclideanLin
            (grad t (ons K grad β ε x₀ t))) := by
  rfl

theorem onsGram_eq (K : Set (EuclideanSpace ℝ (Fin d)))
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    onsGram K grad β ε x₀ t =
      ε • (1 : Matrix (Fin d) (Fin d) ℝ) +
        ∑ s ∈ range t,
          vecMulVec (grad s (ons K grad β ε x₀ s)).ofLp (grad s (ons K grad β ε x₀ s)).ofLp := by
  induction t with
  | zero => simp
  | succ t ih => rw [onsGram_succ, ih, sum_range_succ, add_assoc]

theorem onsGram_posDef (K : Set (EuclideanSpace ℝ (Fin d)))
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β : ℝ) {ε : ℝ} (hε : 0 < ε) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (onsGram K grad β ε x₀ t).PosDef := by
  rw [onsGram_eq]
  exact regularizedGram_posDef hε (fun s => grad s (ons K grad β ε x₀ s)) t

theorem ons_mem {K : Set (EuclideanSpace ℝ (Fin d))} (hcl : IsClosed K) (hK : Convex ℝ K)
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β : ℝ) {ε : ℝ} (hε : 0 < ε) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ K) (t : ℕ) :
    ons K grad β ε x₀ t ∈ K := by
  cases t with
  | zero => exact hx₀
  | succ t =>
    rw [ons_succ]
    exact mahalanobisProj_mem ⟨x₀, hx₀⟩ hcl hK (onsGram_posDef K grad β hε x₀ (t + 1)) _

/-- Adaptive local-norm OMD bound for Online Newton Step: under directional quadratic lower bounds
with curvature `β`, the inter-round Mahalanobis potential drift cancels identically against the
curvature terms, leaving only the initial regularization term and the dual-norm sum. -/
private theorem ons_omd_regret_le {K : Set (EuclideanSpace ℝ (Fin d))} (hcl : IsClosed K)
    (hK : Convex ℝ K) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) {x₀ u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ K) (T : ℕ)
    (hcurv : ∀ t < T,
      let x := ons K grad β ε x₀ t
      f t x - f t u ≤ ⟪grad t x, x - u⟫ - β / 2 * ⟪grad t x, u - x⟫ ^ 2) :
    let x := ons K grad β ε x₀
    let A := onsGram K grad β ε x₀
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      β * ε / 2 * ‖u - x₀‖ ^ 2 +
        1 / (2 * β) * ∑ t ∈ range T,
          (grad t (x t)).ofLp ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ (grad t (x t)).ofLp) := by
  intro x A
  have hpd (t : ℕ) : (A t).PosDef := onsGram_posDef K grad β hε x₀ t
  have hinc (t : ℕ) (v y : EuclideanSpace ℝ (Fin d)) :
      β / 2 * mahalanobisSq (A (t + 1)) (v - y) - β / 2 * mahalanobisSq (A t) (v - y) =
        β / 2 * ⟪grad t (x t), v - y⟫ ^ 2 := by
    dsimp only [A]
    rw [onsGram_succ, mahalanobisSq_add, mahalanobisSq_vecMulVec]
    ring
  refine (bregman_static_curv_regret_le
    (ψ := fun t z => β / 2 * mahalanobisSq (A (t + 1)) z)
    (gradψ := fun t z => β • (A (t + 1)).toEuclideanLin z)
    (μ := fun t v y => β / 2 * ⟪grad t (x t), v - y⟫ ^ 2)
    (f := f) (g := fun t => grad t (x t)) (x := x)
    (stab := fun t => (‖(sqrtEquiv (hpd (t + 1))).symm (grad t (x t))‖ / √β) ^ 2 / 2)
    (u := u) (init := β * ε / 2 * ‖u - x₀‖ ^ 2) T (by positivity)
    (fun _ => bregmanDiv_mahalanobis (hpd _) β .. ▸
      mul_nonneg (by positivity) (mahalanobisSq_nonneg (hpd _).posSemidef _))
    hcurv
    (fun t _ => omd_adaptive_step_le hu
      (primal := fun v => √β * ‖sqrtEquiv (hpd (t + 1)) v‖)
      (dual := fun a => ‖(sqrtEquiv (hpd (t + 1))).symm a‖ / √β)
      (by
        rw [← mul_assoc, div_mul_cancel₀ _ (sqrt_pos.mpr hβ).ne',
          inner_sqrtEquiv_symm (hpd (t + 1))]
        exact real_inner_le_norm _ _)
      (by
        rw [bregmanDiv_mahalanobis (hpd (t + 1)), mul_pow, sq_sqrt hβ.le, map_sub, norm_sub_rev,
          ← map_sub, norm_sq_sqrtEquiv]
        linarith)
      (isAdaptiveOMDStep_mahalanobisProj ⟨u, hu⟩ hcl hK (hpd (t + 1)) hβ (grad t (x t)) (x t)))
    (fun _ => by
      rw [bregmanDiv_mahalanobis (hpd 1)]
      linarith [hinc 0 u (x 0),
        show β / 2 * mahalanobisSq (A 0) (u - x 0) = β * ε / 2 * ‖u - x₀‖ ^ 2 by
          simp only [A, x, onsGram_zero, mahalanobisSq_smul_one, ons_zero]
          ring])
    (fun t _ => by
      rw [bregmanDiv_mahalanobis (hpd _), bregmanDiv_mahalanobis (hpd _),
        hinc (t + 1)])).trans_eq ?_
  congr 1
  simp only [div_pow, sq_sqrt hβ.le, norm_sq_sqrtEquiv_symm, ← sum_div]
  ring

/-- **Closed-form regret bound for Online Newton Step** [Hazan2022, HazanAgarwalKale2007]: for
`α`-exp-concave differentiable losses on a nonempty closed convex set `K ⊆ EuclideanSpace ℝ (Fin d)`
(`0 < d`) of diameter at most `D`, gradients of norm at most `G`, and parameters `β, ε > 0`
satisfying `2 * β ≤ α` and `β * G * D ≤ 3 / 8`, the regret after `T` rounds against every `u ∈ K`
is at most `(β * ε / 2) * D ^ 2 + (d / (2 * β)) * Real.log (1 + T * G ^ 2 / (d * ε))`. -/
theorem ons_regret_le (hd : 0 < d) {K : Set (EuclideanSpace ℝ (Fin d))} (hcl : IsClosed K)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {α β ε D G : ℝ} (hβ : 0 < β) (hε : 0 < ε) (h2β : 2 * β ≤ α) (hβGD : β * G * D ≤ 3 / 8)
    (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) (hG : ∀ t, ∀ x ∈ K, ‖grad t x‖ ≤ G)
    (hEC : ∀ t, IsExpConcaveOn K α (f t))
    (hgrad : ∀ t, ∀ x ∈ K, HasGradientWithinAt (f t) (grad t x) K x)
    {x₀ u : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ K) (hu : u ∈ K) (T : ℕ) :
    ∑ t ∈ range T, (f t (ons K grad β ε x₀ t) - f t u) ≤
      β * ε / 2 * D ^ 2 +
        (d : ℝ) / (2 * β) * Real.log (1 + (T : ℝ) * G ^ 2 / ((d : ℝ) * ε)) := by
  set x := ons K grad β ε x₀
  have hmem (t : ℕ) : x t ∈ K := ons_mem hcl (hEC 0).2.1 grad β hε hx₀ t
  have homd := ons_omd_regret_le hcl (hEC 0).2.1 hβ hε hu T fun t _ =>
    sub_le_inner_sub_of_add_inner_add_le <| (hEC t).quadratic_lower_bound_of_bounds hβ h2β hβGD
      (hmem t) hu (hgrad t (x t) (hmem t)) (hG t (x t) (hmem t)) (hD u hu (x t) (hmem t))
  simp only [onsGram_eq] at homd
  nlinarith [elliptical_potential_le hε hd (fun t => grad t (x t)) (T := T)
      (fun t _ => hG t (x t) (hmem t)),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hD u hu x₀ hx₀) 2)
      (by positivity : 0 ≤ β * ε / 2),
    div_pos one_pos (mul_pos two_pos hβ),
    show 1 / (2 * β) * ((d : ℝ) * Real.log (1 + (T : ℝ) * G ^ 2 / ((d : ℝ) * ε))) =
      (d : ℝ) / (2 * β) * Real.log (1 + (T : ℝ) * G ^ 2 / ((d : ℝ) * ε)) by ring]

/-- Elementary logarithmic estimate for `T ≥ 2`: `4 * (1 + log (1 + T / 64)) ≤ 5 * log (T + 1)`. -/
private theorem four_mul_one_add_log_le_five_mul_log {T : ℕ} (hT : 2 ≤ T) :
    4 * (1 + Real.log (1 + (T : ℝ) / 64)) ≤ 5 * Real.log ((T : ℝ) + 1) := by
  have hT1 : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  real_log [(le_div_iff₀ (by positivity : (0 : ℝ) < 1 + (T : ℝ) / 64)).mpr
      (by cast_linarith : (96 / 33 : ℝ) * (1 + (T : ℝ) / 64) ≤ (T : ℝ) + 1),
    show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9],
    show (3 : ℝ) ≤ (T : ℝ) + 1 by cast_linarith,
    show (3 : ℝ) ^ (4 : ℕ) ≤ 3 * (96 / 33 : ℝ) ^ (4 : ℕ) by norm_num]

/-- **Logarithmic regret of Online Newton Step** [HazanAgarwalKale2007, Hazan2022]: for
`α`-exp-concave differentiable losses on a nonempty closed convex set `K ⊆ EuclideanSpace ℝ (Fin d)`
of diameter at most `D > 0` and gradients of norm at most `G > 0`, tuning
`β = (1 / 2) * min (1 / (4 * G * D)) α` and `ε = 1 / (β ^ 2 * D ^ 2)` guarantees regret at most
`5 * (1 / α + G * D) * d * Real.log (T + 1)` against every `u ∈ K` and for every `d, T : ℕ`. -/
theorem ons_regret_le_log {K : Set (EuclideanSpace ℝ (Fin d))} (hcl : IsClosed K)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {α D G : ℝ} (hD0 : 0 < D) (hG0 : 0 < G)
    (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) (hG : ∀ t, ∀ x ∈ K, ‖grad t x‖ ≤ G)
    (hEC : ∀ t, IsExpConcaveOn K α (f t))
    (hgrad : ∀ t, ∀ x ∈ K, HasGradientWithinAt (f t) (grad t x) K x)
    {x₀ u : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ K) (hu : u ∈ K) (T : ℕ) :
    let β := (1 / 2 : ℝ) * min (1 / (4 * G * D)) α
    let ε := 1 / (β ^ 2 * D ^ 2)
    ∑ t ∈ range T, (f t (ons K grad β ε x₀ t) - f t u) ≤
      5 * (1 / α + G * D) * (d : ℝ) * Real.log ((T : ℝ) + 1) := by
  intro β ε
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [show ∀ t, ons K grad β ε x₀ t = u from fun _ => Subsingleton.elim _ _]
  have hα : 0 < α := (hEC 0).1
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hβ : 0 < β := mul_pos (by norm_num) (lt_min (by positivity) hα)
  have h2β_eq : 2 * β = min (1 / (4 * G * D)) α := by ring
  have hβGD : β * G * D ≤ 1 / 8 := by
    linarith [(le_div_iff₀ (by positivity)).mp (h2β_eq.le.trans (min_le_left _ _))]
  rcases Nat.lt_or_ge T 2 with hTlt | hTge
  · interval_cases T
    · simp
    · simp only [range_one, sum_singleton, ons_zero, Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num]
      nlinarith [(hEC 0).convexOn.add_inner_le_of_hasGradientWithinAt hx₀ hu (hgrad 0 x₀ hx₀),
        (abs_le.mp <| (abs_real_inner_le_norm (grad 0 x₀) (u - x₀)).trans
          (mul_le_mul (hG 0 x₀ hx₀) (hD u hu x₀ hx₀) (norm_nonneg _) hG0.le)).1,
        Real.log_two_gt_d9, mul_pos hG0 hD0,
        show G * D ≤ (1 / α + G * D) * (d : ℝ) by nlinarith [div_pos one_pos hα, mul_pos hG0 hD0]]
  · have hb := ons_regret_le hd hcl hβ (by positivity : 0 < ε) (h2β_eq.le.trans (min_le_right _ _))
      (hβGD.trans (by norm_num)) hD hG hEC hgrad hx₀ hu T
    have hlog_le : Real.log (1 + (T : ℝ) * G ^ 2 / ((d : ℝ) * ε)) ≤ Real.log (1 + (T : ℝ) / 64) :=
      Real.log_le_log (by positivity) <|
        (show 1 + (T : ℝ) * G ^ 2 / ((d : ℝ) * ε) = 1 + (T : ℝ) / (d : ℝ) * (β * G * D) ^ 2 by
          dsimp only [ε]
          field_simp).trans_le <|
        (add_le_add le_rfl (mul_le_mul (div_le_self (Nat.cast_nonneg T) hd1)
          (pow_le_pow_left₀ (by positivity) hβGD 2) (by positivity) (Nat.cast_nonneg T))).trans_eq
          (by ring : _ = 1 + (T : ℝ) / 64)
    have hinv_le : 1 / (2 * β) ≤ 4 * (1 / α + G * D) := by
      rw [h2β_eq]
      rcases min_cases (1 / (4 * G * D)) α with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
        simp only [hm, one_div_one_div] <;>
        linarith [div_pos one_pos hα, mul_pos hG0 hD0]
    have h1 : β * ε / 2 * D ^ 2 + (d : ℝ) / (2 * β) * Real.log (1 + (T : ℝ) / 64) ≤
        (d : ℝ) * (4 * (1 / α + G * D)) * (1 + Real.log (1 + (T : ℝ) / 64)) := by
      rw [show β * ε / 2 * D ^ 2 = 1 / (2 * β) by
          dsimp only [ε]
          field_simp, div_eq_mul_one_div (d : ℝ)]
      nlinarith [mul_le_mul_of_nonneg_left hinv_le (Nat.cast_nonneg d),
        div_pos one_pos (by positivity : 0 < 2 * β),
        Real.log_nonneg (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ (T : ℝ) / 64))]
    nlinarith [mul_le_mul_of_nonneg_left (four_mul_one_add_log_le_five_mul_log hTge)
        (show 0 ≤ (1 / α + G * D) * (d : ℝ) by positivity),
      mul_le_mul_of_nonneg_left hlog_le (show 0 ≤ (d : ℝ) / (2 * β) by positivity)]

end ONS

end Cslib.MachineLearning.OnlineLearning.OCO
