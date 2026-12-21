/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.CircuitImbalance
public import CslibFrontier.Init
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Tactic.Ring

/-!
# Marked-Coordinate Subspace Dichotomy and Homogeneous Slack Encoding

This module builds the marked-coordinate subspace dichotomy on `dotOrthogonal` and the homogeneous
slack-space encoding (`slackMap`) used in Section 2 of [OpenAI2026StronglyPolynomialLP].

It reuses `Matrix.not_exists_mulVec_le_iff` from
`CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas` and
`Cslib.LinearAlgebra.CircuitImbalance.dotOrthogonal` from
`CslibFrontier.Foundations.LinearAlgebra.Matrix.CircuitImbalance`; general conic Carathéodory
reduction and sparse Farkas certificates (`Cslib.ForMathlib.Matrix.SparseFarkasCertificate`,
`exists_sparse_farkas_certificate_supported`, `exists_mulVec_le_or_sparse_farkas`) live directly
in `CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas`.

## Main definitions

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.slackMap`: homogeneous slack embedding
  `(β, u) ↦ (β, β • b - A *ᵥ u)`.

## Main results

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.subspace_coordinate_alternative`:
  exactly one of `W` and `dotOrthogonal W` contains a nonnegative vector positive at `i`.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.slack_primal_iff`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.slack_orthogonal_iff`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.slack_dual_iff`: equivalence between
  LP feasibility / Farkas certificates and marked-coordinate witnesses in `range (slackMap A b)`
  and its `dotOrthogonal`.

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP], Section 2.1
* [A. Schrijver, *Theory of Linear and Integer Programming*][Schrijver1986], Section 7.3
* Adapted from `openai/math` at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules `OAI.Optimization.LinearProgramming.Farkas.Subspace`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial

open Matrix Cslib.LinearAlgebra.CircuitImbalance
open scoped Matrix

section SubspaceAlternative

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Marked-coordinate subspace dichotomy** ([OpenAI2026StronglyPolynomialLP], Section 2.1):
for every subspace `W ≤ (Fin n → K)` and coordinate `i`, exactly one of `W` and
`dotOrthogonal W` contains a nonnegative vector strictly positive at `i`. -/
theorem subspace_coordinate_alternative {n : ℕ} (W : Submodule K (Fin n → K)) (i : Fin n) :
    (∃ x ∈ W, 0 ≤ x ∧ 0 < x i) ↔
      ¬ ∃ y ∈ dotOrthogonal W, 0 ≤ y ∧ 0 < y i := by
  constructor
  · rintro ⟨x, hx, hx₀, hxi⟩ ⟨y, hy, hy₀, hyi⟩
    have hxy : 0 < y ⬝ᵥ x := Finset.sum_pos' (fun j _ => mul_nonneg (hy₀ j) (hx₀ j))
      ⟨i, Finset.mem_univ _, mul_pos hyi hxi⟩
    exact hxy.ne' (hy x hx)
  · intro hno
    let e := (Module.finBasis K W).equivFun
    let f := W.subtype.comp e.symm.toLinearMap
    let M := LinearMap.toMatrix' f
    let u : Fin n → K := Pi.single i 1
    by_cases hfeas : ∃ z, (-M) *ᵥ z ≤ -u
    · obtain ⟨z, hz⟩ := hfeas
      have hdom : u ≤ M *ᵥ z := fun j => by
        simpa only [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hz j
      have hm : M *ᵥ z ∈ W := by
        rw [LinearMap.toMatrix'_mulVec]
        exact (e.symm z).property
      have hu₀ : 0 ≤ u := Pi.single_nonneg.mpr zero_le_one
      have hui : (1 : K) ≤ (M *ᵥ z) i := by simpa [u] using hdom i
      exact ⟨_, hm, hu₀.trans hdom, zero_lt_one.trans_le hui⟩
    · obtain ⟨y, hy, hM, hu⟩ := (Matrix.not_exists_mulVec_le_iff (-M) (-u)).mp hfeas
      apply False.elim ∘ hno
      have hM₀ : y ᵥ* M = 0 := by simpa [Matrix.vecMul_neg] using hM
      have hyi : 0 < y i := by
        have : -(y i) < 0 := by simpa [u] using hu
        linarith
      refine ⟨y, fun x hx => ?_, hy, hyi⟩
      have heq : M *ᵥ e ⟨x, hx⟩ = x := by simp [M, f]
      rw [← heq, Matrix.dotProduct_mulVec, hM₀, zero_dotProduct]

variable {m d : ℕ}

/-- Homogeneous slack parametrization `(β, u) ↦ (β, β • b - A *ᵥ u)` embedding LP feasibility
into the nonnegative orthant of a subspace of `K ^ (m + 1)`. -/
@[expose] def slackMap (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :
    (K × (Fin d → K)) →ₗ[K] (Fin (m + 1) → K) where
  toFun z := Fin.cons z.1 (z.1 • b - A *ᵥ z.2)
  map_add' z w := by
    ext i
    refine Fin.cases rfl (fun j => ?_) i
    simp [Matrix.mulVec_add, add_smul]
    ring
  map_smul' r z := by
    ext i
    refine Fin.cases rfl (fun j => ?_) i
    simp [Matrix.mulVec_smul, mul_sub, mul_assoc]

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp, scoped grind =]
theorem slackMap_zero (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (β : K) (u : Fin d → K) :
    slackMap A b (β, u) 0 = β := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp, scoped grind =]
theorem slackMap_succ (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (β : K) (u : Fin d → K)
    (j : Fin m) : slackMap A b (β, u) j.succ = β * b j - (A *ᵥ u) j := rfl

/-- A nonnegative vector in `range (slackMap A b)` positive at coordinate `0` is equivalent to a
primal feasible point `A *ᵥ x ≤ b` over the same ordered field `K`. -/
theorem slack_primal_iff (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :
    (∃ w ∈ LinearMap.range (slackMap A b), 0 ≤ w ∧ 0 < w 0) ↔ ∃ x, A *ᵥ x ≤ b := by
  constructor
  · rintro ⟨_, ⟨⟨β, u⟩, rfl⟩, hn, hp⟩
    change 0 < β at hp
    refine ⟨β⁻¹ • u, fun i => ?_⟩
    rw [Matrix.mulVec_smul]
    change β⁻¹ * (A *ᵥ u) i ≤ b i
    have hi : 0 ≤ β * b i - (A *ᵥ u) i := hn i.succ
    simpa only [div_eq_inv_mul] using
      (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using sub_nonneg.mp hi)
  · rintro ⟨x, hx⟩
    refine ⟨slackMap A b (1, x), ⟨_, rfl⟩, fun i => ?_, zero_lt_one⟩
    refine Fin.cases zero_le_one (fun j => ?_) i
    change 0 ≤ 1 * b j - (A *ᵥ x) j
    simpa only [one_mul, sub_nonneg] using hx j

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem slack_pairing (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (β q : K)
    (u : Fin d → K) (y : Fin m → K) :
    (Fin.cons q y : Fin (m + 1) → K) ⬝ᵥ slackMap A b (β, u) =
      β * (q + b ⬝ᵥ y) - (Aᵀ *ᵥ y) ⬝ᵥ u := by
  have hdot : (Fin.cons q y : Fin (m + 1) → K) ⬝ᵥ slackMap A b (β, u) =
      q * β + y ⬝ᵥ (β • b - A *ᵥ u) := by
    simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, slackMap_zero,
      slackMap_succ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hdot, dotProduct_sub, dotProduct_smul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    dotProduct_comm y b, smul_eq_mul]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Membership in `dotOrthogonal (range (slackMap A b))` is equivalent to the two homogeneous
Farkas equations `Aᵀ *ᵥ y = 0` and `b ⬝ᵥ y = -q`. -/
theorem slack_orthogonal_iff (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (q : K)
    (y : Fin m → K) :
    (Fin.cons q y : Fin (m + 1) → K) ∈ dotOrthogonal (LinearMap.range (slackMap A b)) ↔
      Aᵀ *ᵥ y = 0 ∧ b ⬝ᵥ y = -q := by
  constructor
  · intro h
    have hh (β : K) (u : Fin d → K) : β * (q + b ⬝ᵥ y) - (Aᵀ *ᵥ y) ⬝ᵥ u = 0 :=
      (slack_pairing A b β q u y).symm.trans (h _ ⟨(β, u), rfl⟩)
    refine ⟨dotProduct_eq_zero _ (fun u => ?_), ?_⟩
    · simpa using hh 0 u
    · have hsum : q + b ⬝ᵥ y = 0 := by simpa using hh 1 0
      exact eq_neg_of_add_eq_zero_right hsum
  · rintro ⟨hne, heq⟩ _ ⟨⟨β, u⟩, rfl⟩
    simp [slack_pairing, hne, heq]

/-- A nonnegative vector in `dotOrthogonal (range (slackMap A b))` positive at coordinate `0` is
equivalent to a Farkas infeasibility certificate for `A *ᵥ x ≤ b`. -/
theorem slack_dual_iff (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :
    (∃ w ∈ dotOrthogonal (LinearMap.range (slackMap A b)), 0 ≤ w ∧ 0 < w 0) ↔
      ∃ y : Fin m → K, 0 ≤ y ∧ Aᵀ *ᵥ y = 0 ∧ b ⬝ᵥ y < 0 := by
  constructor
  · rintro ⟨w, hw, hn, hp⟩
    have ho := (slack_orthogonal_iff A b (w 0) (Fin.tail w)).mp (by simpa using hw)
    exact ⟨Fin.tail w, fun i => hn i.succ, ho.1, ho.2.trans_lt (neg_neg_of_pos hp)⟩
  · rintro ⟨y, hn, hA, hneg⟩
    refine ⟨Fin.cons (-(b ⬝ᵥ y)) y, (slack_orthogonal_iff _ _ _ _).mpr ⟨hA, by simp⟩,
      fun i => Fin.cases (neg_pos.mpr hneg).le hn i, neg_pos.mpr hneg⟩

end SubspaceAlternative

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial
