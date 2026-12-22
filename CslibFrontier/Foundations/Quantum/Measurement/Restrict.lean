/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.Measurement

/-!
# Restricting a state to a set of outcomes

The restriction `Cslib.Quantum.restrictOutcomes S` keeps the amplitudes of a state on the outcomes
in `S`. It is a linear map whose squared norm is the probability of measuring an outcome in `S`
(`Cslib.Quantum.norm_restrictOutcomes_sq`), so a measurement probability is a quadratic form
`‖R ψ‖²` with `R` linear. The inner product of two restrictions is the overlap of the states on
`S` (`Cslib.Quantum.inner_restrictOutcomes`).

The projection `Cslib.Quantum.projOutcomes p` instead stays in the same space: it keeps the
amplitudes on the outcomes satisfying `p` and zeroes the others. A state is the sum of its
projections on `p` and on `¬p` (`Cslib.Quantum.projOutcomes_add_projOutcomes_not`).

## Main definitions

* `Cslib.Quantum.restrictOutcomes`: the amplitudes on a set of outcomes.
* `Cslib.Quantum.projOutcomes`: the projection onto the outcomes satisfying a predicate.

## Main results

* `Cslib.Quantum.norm_restrictOutcomes_sq`: `‖R_S ψ‖² = measureProb ψ S`.
* `Cslib.Quantum.inner_restrictOutcomes`: `⟪R_S φ, R_S ψ⟫ = ∑_{y ∈ S} conj(φ_y) ψ_y`.
* `Cslib.Quantum.projOutcomes_add_projOutcomes_not`: `P_p ψ + P_{¬p} ψ = ψ`.
* `Cslib.Quantum.norm_projOutcomes_sq`, `Cslib.Quantum.norm_projOutcomes_sq_mem`,
  `Cslib.Quantum.sum_sq_norm_projOutcomes_fibers`,
  `Cslib.Quantum.norm_projOutcomes_sq_add_not`, `Cslib.Quantum.norm_projOutcomes_le`,
  `Cslib.Quantum.norm_projOutcomes_iso_step_le`: norm identities, contraction, and one-step
  isometry stability for `projOutcomes`.
* `Cslib.Quantum.projOutcomes_idem`, `Cslib.Quantum.inner_projOutcomes_right`,
  `Cslib.Quantum.inner_projOutcomes_eq_zero`: idempotency, self-adjointness, and orthogonality of
  `projOutcomes`.
-/

public section

namespace Cslib.Quantum

open Finset

variable {ι : Type*}

/-- The **restriction to the outcomes in `S`**: the vector of amplitudes of a state on `S`. -/
@[expose] noncomputable def restrictOutcomes (S : Finset ι) :
    EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ S where
  toFun ψ := WithLp.toLp 2 fun y => ψ.ofLp y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem restrictOutcomes_apply (S : Finset ι) (ψ : EuclideanSpace ℂ ι) (y : S) :
    (restrictOutcomes S ψ).ofLp y = ψ.ofLp y :=
  rfl

/-- The squared norm of the restriction to `S` is the probability of an outcome in `S`. -/
theorem norm_restrictOutcomes_sq (S : Finset ι) (ψ : EuclideanSpace ℂ ι) :
    ‖restrictOutcomes S ψ‖ ^ 2 = measureProb ψ S := by
  rw [EuclideanSpace.norm_sq_eq, measureProb]
  exact sum_coe_sort S fun y => ‖ψ.ofLp y‖ ^ 2

/-- The inner product of two restrictions to `S` is the overlap of the states on `S`. -/
theorem inner_restrictOutcomes (S : Finset ι) (φ ψ : EuclideanSpace ℂ ι) :
    inner ℂ (restrictOutcomes S φ) (restrictOutcomes S ψ) =
      ∑ y ∈ S, star (φ.ofLp y) * ψ.ofLp y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine (sum_coe_sort S fun y => ψ.ofLp y * star (φ.ofLp y)).trans ?_
  exact sum_congr rfl fun y _ => mul_comm _ _

/-- The **projection onto the outcomes satisfying `p`**: it keeps the amplitudes on those outcomes
and zeroes the others. -/
@[expose] noncomputable def projOutcomes (p : ι → Prop) [DecidablePred p] :
    EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι where
  toFun ψ := WithLp.toLp 2 fun y => if p y then ψ.ofLp y else 0
  map_add' ψ φ := by
    ext y
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c ψ := by
    ext y
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

@[simp] theorem projOutcomes_apply (p : ι → Prop) [DecidablePred p] (ψ : EuclideanSpace ℂ ι)
    (y : ι) : (projOutcomes p ψ).ofLp y = if p y then ψ.ofLp y else 0 :=
  rfl

/-- A state is the sum of its projections onto the outcomes satisfying `p` and the others. -/
theorem projOutcomes_add_projOutcomes_not (p : ι → Prop) [DecidablePred p]
    (ψ : EuclideanSpace ℂ ι) : projOutcomes p ψ + projOutcomes (fun y => ¬p y) ψ = ψ := by
  ext y
  simp only [WithLp.ofLp_add, Pi.add_apply, projOutcomes_apply]
  split_ifs <;> simp_all

/-- Projecting twice projects onto the outcomes satisfying both predicates. -/
theorem projOutcomes_projOutcomes (p q : ι → Prop) [DecidablePred p] [DecidablePred q]
    (ψ : EuclideanSpace ℂ ι) :
    projOutcomes p (projOutcomes q ψ) = projOutcomes (fun y => p y ∧ q y) ψ := by
  ext y
  simp only [projOutcomes_apply]
  split_ifs <;> simp_all

/-- Outcome projection is idempotent: `P_p (P_p ψ) = P_p ψ`. -/
@[simp] theorem projOutcomes_idem (p : ι → Prop) [DecidablePred p] (ψ : EuclideanSpace ℂ ι) :
    projOutcomes p (projOutcomes p ψ) = projOutcomes p ψ := by
  ext y
  simp only [projOutcomes_apply]
  split_ifs <;> simp

/-- The squared norm of `projOutcomes p ψ` is the probability of outcomes satisfying `p`. -/
theorem norm_projOutcomes_sq [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (ψ : EuclideanSpace ℂ ι) : ‖projOutcomes p ψ‖ ^ 2 = measureProb ψ (univ.filter p) := by
  rw [EuclideanSpace.norm_sq_eq, measureProb, ← sum_filter_add_sum_filter_not univ p,
    sum_eq_zero (s := univ.filter fun y => ¬p y)
      fun y hy => by simp [projOutcomes_apply, (mem_filter.1 hy).2], add_zero]
  exact sum_congr rfl fun y hy => by simp [projOutcomes_apply, (mem_filter.1 hy).2]

/-- The squared norm of `projOutcomes (· ∈ S) ψ` is `measureProb ψ S`. -/
theorem norm_projOutcomes_sq_mem [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (ψ : EuclideanSpace ℂ ι) : ‖projOutcomes (· ∈ S) ψ‖ ^ 2 = measureProb ψ S := by
  simpa only [filter_mem_eq_inter, univ_inter] using norm_projOutcomes_sq (· ∈ S) ψ

/-- Pythagorean decomposition of squared norm across `projOutcomes p` and `projOutcomes (¬ p ·)`. -/
theorem norm_projOutcomes_sq_add_not [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (ψ : EuclideanSpace ℂ ι) :
    ‖projOutcomes p ψ‖ ^ 2 + ‖projOutcomes (fun y => ¬p y) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [norm_projOutcomes_sq, norm_projOutcomes_sq, measureProb, measureProb,
    sum_filter_add_sum_filter_not, EuclideanSpace.norm_sq_eq]

/-- Squared norms sum to the input norm squared across the fibers of a basis readout. -/
theorem sum_sq_norm_projOutcomes_fibers {B M : Type*} [Fintype B] [Fintype M] [DecidableEq M]
    (readout : B → M) (ϕ : EuclideanSpace ℂ B) :
    ∑ m, ‖projOutcomes (fun x => readout x = m) ϕ‖ ^ 2 = ‖ϕ‖ ^ 2 := by
  simp_rw [norm_projOutcomes_sq, EuclideanSpace.norm_sq_eq, measureProb, sum_filter]
  rw [sum_comm]
  simp

/-- Projecting onto a predicate `p` cannot increase norm. -/
theorem norm_projOutcomes_le [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (ψ : EuclideanSpace ℂ ι) : ‖projOutcomes p ψ‖ ≤ ‖ψ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_projOutcomes_sq, ← measureProb_univ]
  exact measureProb_le_measureProb_univ _ _

/-- One-step stability bound for an isometry `O` on a predicate `p`: if `O` maps the complement
projection `projOutcomes (¬ p ·) φ` into `p` with norm at most `δ * ‖projOutcomes (¬ p ·) φ‖`,
then `‖projOutcomes p (O φ)‖ ≤ ‖projOutcomes p φ‖ + δ * ‖φ‖`. -/
theorem norm_projOutcomes_iso_step_le [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (O : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (φ : EuclideanSpace ℂ ι) {δ : ℝ} (hδ : 0 ≤ δ)
    (htr : ‖projOutcomes p (O (projOutcomes (fun x => ¬p x) φ))‖ ≤
      δ * ‖projOutcomes (fun x => ¬p x) φ‖) :
    ‖projOutcomes p (O φ)‖ ≤ ‖projOutcomes p φ‖ + δ * ‖φ‖ := by
  have hsplit : O φ = O (projOutcomes p φ) + O (projOutcomes (fun x => ¬p x) φ) := by
    rw [← map_add, projOutcomes_add_projOutcomes_not]
  rw [hsplit, map_add]
  have h1 : ‖projOutcomes p (O (projOutcomes p φ))‖ ≤ ‖projOutcomes p φ‖ :=
    (norm_projOutcomes_le p _).trans_eq (O.norm_map _)
  have h2 : ‖projOutcomes p (O (projOutcomes (fun x => ¬p x) φ))‖ ≤ δ * ‖φ‖ :=
    htr.trans (mul_le_mul_of_nonneg_left (norm_projOutcomes_le _ _) hδ)
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Projections onto disjoint outcome predicates are orthogonal. -/
theorem inner_projOutcomes_eq_zero [Fintype ι] (p q : ι → Prop)
    [DecidablePred p] [DecidablePred q] (hpq : ∀ y, ¬(p y ∧ q y))
    (φ ψ : EuclideanSpace ℂ ι) :
    inner ℂ (projOutcomes p φ) (projOutcomes q ψ) = 0 := by
  rw [PiLp.inner_apply]
  refine sum_eq_zero fun y _ => ?_
  by_cases hp : p y
  · simp [projOutcomes_apply, hp, show ¬q y from fun hq => hpq y ⟨hp, hq⟩]
  · simp [projOutcomes_apply, hp]

/-- Outcome projection is self-adjoint under the complex inner product:
`⟪φ, P_p ψ⟫ = ⟪P_p φ, ψ⟫`. -/
theorem inner_projOutcomes_right [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (φ ψ : EuclideanSpace ℂ ι) :
    inner ℂ φ (projOutcomes p ψ) = inner ℂ (projOutcomes p φ) ψ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine sum_congr rfl fun y _ => ?_
  by_cases hp : p y <;> simp [projOutcomes_apply, hp]

end Cslib.Quantum
