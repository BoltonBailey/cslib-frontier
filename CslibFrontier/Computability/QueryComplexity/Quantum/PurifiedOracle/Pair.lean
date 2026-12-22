/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.Sparse
import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.Occupation
import Mathlib.Analysis.Matrix.Hermitian

/-!
# Occupation of a pair across a local query

Projecting onto occupation of both cells before or after the query gives the same
result on every address sector except the two cells themselves. The difference
on each of those sectors factors through a uniformity test before or after the query.

* `IsLocalKraus.occupiedAt_mul_ctrl_sub` gives these terms for each outcome.
* `IsLocalKraus.sum_norm_sq_occupiedAt_onDevice_le` bounds the total squared norm
  of their inputs using sparsity, independently of the number of addresses.
-/

public section

namespace Cslib.Quantum.PurifiedOracle

open Matrix TableRegister Finset

variable {X : Type*} [Fintype X] [DecidableEq X] {V : X → Type*} [∀ x, Fintype (V x)]
  [∀ x, DecidableEq (V x)] {D : Type*} [Fintype D] [DecidableEq D]

variable {Rep : Type*} [Fintype Rep] {Q : Rep → Table V → Matrix D D ℂ}
  {A : Option X → Matrix D D ℂ}

private theorem commute_off_address (hQ : IsLocalKraus Q A) (r : Rep) (a : Option X)
    (y : X) (ha : a ≠ some y) :
    Commute (occupiedAt V D y) (ctrl (Q r) * onDevice (A a)) := by
  rw [onDevice_eq_ctrl, ctrl_mul]
  refine (Commute.one_left _).sub_left (ctrl_commute_onRegister y ?_ _).symm
  intro T T' hTT'
  cases a with
  | none => exact hQ.local_none r T T'
  | some x => exact hQ.local_some r x T T' (hTT' x fun h => ha (congrArg some h))

private theorem address_term {S : Type*} [Ring S] (E R C A : S)
    (h : Commute R (C * A)) (he : Commute A E) (hr : Commute A R) :
    (1 - E) * R * (C * A) - C * A * ((1 - E) * R) = (C * E - E * C) * R * A := by
  rw [mul_assoc, h.eq, ← mul_assoc, ← mul_assoc (C * A) (1 - E), ← sub_mul,
    sub_mul 1 E, one_mul, mul_sub, mul_one, sub_sub_sub_cancel_left, mul_assoc C A E, he.eq,
    ← mul_assoc C E, ← mul_assoc E C, ← sub_mul _ _ A, mul_assoc _ A R, hr.eq, mul_assoc _ R A]

/-- The commutator of a two-cell occupation test and a local query has one term
for each ordering of the two distinct cells. In each term the unqueried cell
must already be occupied. -/
theorem IsLocalKraus.occupiedAt_mul_ctrl_sub (hQ : IsLocalKraus Q A) (r : Rep)
    {p : X × X} (hp : p.1 ≠ p.2) :
    let B := occupiedAt V D p.1 * occupiedAt V D p.2
    B * ctrl (Q r) - ctrl (Q r) * B =
      ∑ j ∈ ({p, p.swap} : Finset (X × X)),
        (ctrl (Q r) * uniformAt V D j.1 - uniformAt V D j.1 * ctrl (Q r)) * occupiedAt V D j.2 *
          onDevice (A (some j.1)) := by
  dsimp only
  set C := ctrl (Q r)
  have hsplit : C = ∑ a, C * onDevice (A a) := by
    simp only [onDevice_eq_ctrl, ctrl_mul, C]
    exact hQ.ctrl_eq_sum r
  have hne : p ≠ p.swap := fun h => hp (congrArg Prod.fst h)
  rw [Finset.sum_pair hne]
  conv_lhs => rw [hsplit]
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    Fintype.sum_eq_add (some p.1) (some p.2) (by simpa using hp)]
  · congr 1
    · exact address_term (uniformAt V D p.1) _ _ _
        (commute_off_address hQ r _ _ (by simpa using hp))
        (onRegister_commute_onDevice p.1 _ _).symm (occupiedAt_commute_onDevice p.2 _).symm
    · rw [(occupiedAt_commute p.1 p.2).eq]
      exact address_term (uniformAt V D p.2) _ _ _
        (commute_off_address hQ r _ _ (by simpa using hp.symm))
        (onRegister_commute_onDevice p.2 _ _).symm (occupiedAt_commute_onDevice p.1 _).symm
  · rintro a ⟨ha, hb⟩
    exact sub_eq_zero.mpr ((commute_off_address hQ r a _ ha).mul_left
      (commute_off_address hQ r a _ hb)).eq

omit [DecidableEq X] [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)] in
private theorem sum_norm_sq_address (hQ : IsLocalKraus Q A) (u : EuclideanSpace ℂ D) :
    ∑ a, ‖(A a).toEuclideanLin u‖ ^ 2 = ‖u‖ ^ 2 := by
  have h (a) : ‖(A a).toEuclideanLin u‖ ^ 2 =
      RCLike.re (inner ℂ u ((A a).toEuclideanLin u)) := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),
      (isSymmetric_toEuclideanLin_iff.2 (hQ.isHermitian a)) u, ← toEuclideanLin_mul_apply,
      hQ.mul_self]
  rw [sum_congr rfl fun a _ => h a, ← map_sum, ← inner_sum, ← LinearMap.sum_apply,
    ← map_sum, hQ.sum_eq_one, Matrix.toLpLin_one, LinearMap.id_apply, inner_self_eq_norm_sq]

/-- The input vectors in the two-cell commutator have total squared norm at most
`k ‖φ‖²`. The sum includes both orderings of each pair and even the diagonal.
For a fixed occupied cell the query address sectors share its mass. -/
theorem IsLocalKraus.sum_norm_sq_occupiedAt_onDevice_le (hQ : IsLocalKraus Q A)
    {k : ℕ} {φ : EuclideanSpace ℂ (D × Table V)} (hφ : Sparse k φ) :
    ∑ j : X × X, ‖(occupiedAt V D j.2).toEuclideanLin
        ((onDevice (A (some j.1))).toEuclideanLin φ)‖ ^ 2 ≤ k * ‖φ‖ ^ 2 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine le_trans ?_ (sum_norm_sq_occupiedAt_le hφ)
  refine Finset.sum_le_sum fun w _ => ?_
  simp only [toEuclideanLin_comm_apply (occupiedAt_commute_onDevice _ _)]
  let ψ := (occupiedAt V D w).toEuclideanLin φ
  have hall : ∑ a, ‖(onDevice (A a)).toEuclideanLin ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    simp only [norm_sq_eq_sum_slice (φ := ψ),
      norm_sq_eq_sum_slice ((onDevice _).toEuclideanLin ψ), slice_onDevice]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ => sum_norm_sq_address hQ _
  rw [Fintype.sum_option] at hall
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq hall

end Cslib.Quantum.PurifiedOracle
