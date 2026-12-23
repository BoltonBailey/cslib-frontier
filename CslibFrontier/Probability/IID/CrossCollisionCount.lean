/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.IID.CollisionCount
import CslibFrontier.Tactic.SumRing

/-!
# Cross-collision counts of two independent samples

`Cslib.Probability.PMF.crossCollisionCount x y` is the number of pairs `(i, j)` of positions with
`x i = y j`, for samples `x : Fin k → α` and `y : Fin l → α`. It is the sum over values `a` of the
products of the occurrence counts of `a` in `x` and in `y` (`crossCollisionCount_eq_sum`).

Let `x` be `k` independent draws from `p` and `y`, independently, `l` independent draws from `q`.
Write `t = ∑ a, p(a) q(a)`, `u = ∑ a, p(a) q(a)²` and `v = ∑ a, p(a)² q(a)`. Then:
* the cross-collision count has mean `k l t` (`sum_sum_iid_mul_crossCollisionCount`);
* its second moment is `k l t + k (k - 1) l v + k l (l - 1) u + k (k - 1) l (l - 1) t²`
  (`sum_sum_iid_mul_crossCollisionCount_sq`);
* its joint moment with the collision count of `x` is
  `k (k - 1) (k - 2) l ‖p‖₂² t / 2 + k (k - 1) l v`
  (`sum_sum_iid_mul_collisionCount_mul_crossCollisionCount`); the joint moment with the
  collision count of `y` is symmetric
  (`sum_sum_iid_mul_crossCollisionCount_mul_collisionCount`).

These are the moments of the collision-based closeness tester
[Diakonikolas–Gouleakis–Peebles–Price, §3][DiakonikolasGouleakisPeeblesPrice2019] (section numbers
follow arXiv:1611.03579v1). Each follows from the occurrence-count moments of
`CslibFrontier.Probability.IID.CollisionCount` and the independence of the two samples.

## Main definitions

* `Cslib.Probability.PMF.crossCollisionCount`: the number of colliding pairs across two samples.

## Main results

* `Cslib.Probability.PMF.crossCollisionCount_eq_sum`: the count as a sum of products of occurrence
  counts.
* `Cslib.Probability.PMF.collisionCount_append`: the collision count of two samples put end to
  end, [Kullback, App. G, eq. (9)][Kullback1938].
* `Cslib.Probability.PMF.sum_sum_iid_mul_crossCollisionCount`: the mean.
* `Cslib.Probability.PMF.sum_sum_iid_mul_crossCollisionCount_sq`: the second moment.
* `Cslib.Probability.PMF.sum_sum_iid_mul_collisionCount_mul_crossCollisionCount`,
  `sum_sum_iid_mul_crossCollisionCount_mul_collisionCount`: the joint moments with the collision
  counts of each sample.

## References

* [I. Diakonikolas, T. Gouleakis, J. Peebles and E. Price, *Collision-based testers are optimal
  for uniformity and closeness*][DiakonikolasGouleakisPeeblesPrice2019]
* [S. Kullback, *Statistical Methods in Cryptanalysis*][Kullback1938], revised edition, App. G,
  p. 157
-/

public section

namespace Cslib.Probability.PMF

open Finset

variable {α : Type*} [DecidableEq α]

/-- The number of pairs `(i, j)` of positions with `x i = y j`. -/
@[expose] def crossCollisionCount {k l : ℕ} (x : Fin k → α) (y : Fin l → α) : ℕ :=
  #{ij : Fin k × Fin l | x ij.1 = y ij.2}

/-- **Collisions of two samples put end to end** are the collisions within each plus the pairs
across them. This is [Kullback, App. G, eq. (9)][Kullback1938], `φ = φ₁ + φ₂ + 2χ`, where Kullback
counts each colliding pair in both orders, so that `φ = 2 · collisionCount`. -/
theorem collisionCount_append {k l : ℕ} (x : Fin k → α) (y : Fin l → α) :
    collisionCount (Fin.append x y) =
      collisionCount x + collisionCount y + crossCollisionCount x y := by
  have h₁ (i : Fin k) (j : Fin l) : (i : ℕ) < k + j := by omega
  have h₂ (i : Fin k) (j : Fin l) : ¬ k + (j : ℕ) < i := by omega
  simp only [collisionCount, crossCollisionCount, card_filter, Fintype.sum_prod_type,
    Fin.sum_univ_add, Fin.append_left, Fin.append_right, Fin.lt_def, Fin.val_castAdd,
    Fin.val_natAdd, Nat.add_lt_add_iff_left, h₁, h₂, true_and, false_and, ite_false,
    sum_const_zero, add_zero, sum_add_distrib]
  ring

variable [Fintype α]

/-- The cross-collision count is the sum over values of the products of their occurrence counts
in the two samples. -/
theorem crossCollisionCount_eq_sum {k l : ℕ} (x : Fin k → α) (y : Fin l → α) :
    (crossCollisionCount x y : ℝ) = ∑ a, (occurrenceCount x a : ℝ) * occurrenceCount y a := by
  simp only [crossCollisionCount, ← Finset.sum_boole, Fintype.sum_prod_type,
    occurrenceCount_eq_sum, sum_mul_sum]
  have h (i : Fin k) (j : Fin l) :
      ∑ a : α, (if x i = a then (1 : ℝ) else 0) * (if y j = a then 1 else 0) =
        if x i = y j then 1 else 0 := by
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    exact if_congr eq_comm rfl rfl
  simp only [← h]
  exact (sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm

section Moments

variable (p q : PMF α) (k l : ℕ)

omit [DecidableEq α] in
/-- Independence: the double expectation of a sum of products of a function of `x` and a function
of `y` is the sum of the products of their expectations. -/
private theorem sum_sum_mul_sum {ι : Type*} [Fintype ι] (f : ι → (Fin k → α) → ℝ)
    (g : ι → (Fin l → α) → ℝ) :
    ∑ x, ∑ y, (iid p k x).toReal * (iid q l y).toReal * ∑ i, f i x * g i y =
      ∑ i, (∑ x, (iid p k x).toReal * f i x) * ∑ y, (iid q l y).toReal * g i y := by
  sum_ring

/-- **Mean of the cross-collision count**: for `k` draws from `p` and `l` independent draws from
`q`, the expected number of colliding pairs across the samples is `k l ∑ a, p(a) q(a)`. -/
theorem sum_sum_iid_mul_crossCollisionCount :
    ∑ x, ∑ y, (iid p k x).toReal * (iid q l y).toReal * crossCollisionCount x y =
      k * l * ∑ a, (p a).toReal * (q a).toReal := by
  simp only [crossCollisionCount_eq_sum]
  rw [sum_sum_mul_sum]
  sum_ring [sum_iid_mul_occurrenceCount]

/-- **Second moment of the cross-collision count**: with `t = ∑ a, p(a) q(a)`,
`u = ∑ a, p(a) q(a)²` and `v = ∑ a, p(a)² q(a)`, it is
`k l t + k (k - 1) l v + k l (l - 1) u + k (k - 1) l (l - 1) t²`. -/
theorem sum_sum_iid_mul_crossCollisionCount_sq :
    ∑ x, ∑ y, (iid p k x).toReal * (iid q l y).toReal * (crossCollisionCount x y : ℝ) ^ 2 =
      k * l * ∑ a, (p a).toReal * (q a).toReal +
        k * (k - 1) * l * ∑ a, (p a).toReal ^ 2 * (q a).toReal +
        k * l * (l - 1) * ∑ a, (p a).toReal * (q a).toReal ^ 2 +
        k * (k - 1) * l * (l - 1) * (∑ a, (p a).toReal * (q a).toReal) ^ 2 := by
  have hsq (x : Fin k → α) (y : Fin l → α) : (crossCollisionCount x y : ℝ) ^ 2 =
      ∑ ab : α × α, ((occurrenceCount x ab.1 : ℝ) * occurrenceCount x ab.2) *
        ((occurrenceCount y ab.1 : ℝ) * occurrenceCount y ab.2) := by
    rw [← Finset.univ_product_univ, sum_product]
    sum_ring [crossCollisionCount_eq_sum]
  simp only [hsq]
  rw [sum_sum_mul_sum, Fintype.sum_prod_type]
  simp only [sum_iid_mul_occurrenceCount_mul_occurrenceCount]
  have hinner (a : α) : ∑ b : α,
      (k * (k - 1) * (p a).toReal * (p b).toReal + k * (if a = b then (p a).toReal else 0)) *
        (l * (l - 1) * (q a).toReal * (q b).toReal + l * (if a = b then (q a).toReal else 0)) =
      k * (k - 1) * l * (l - 1) * ((p a).toReal * (q a).toReal) *
          ∑ b, (p b).toReal * (q b).toReal +
        k * (k - 1) * l * ((p a).toReal ^ 2 * (q a).toReal) +
        k * l * (l - 1) * ((p a).toReal * (q a).toReal ^ 2) +
        k * l * ((p a).toReal * (q a).toReal) := by
    have hexp (b : α) :
        (k * (k - 1) * (p a).toReal * (p b).toReal + k * (if a = b then (p a).toReal else 0)) *
          (l * (l - 1) * (q a).toReal * (q b).toReal + l * (if a = b then (q a).toReal else 0)) =
        k * (k - 1) * l * (l - 1) * ((p a).toReal * (q a).toReal) *
            ((p b).toReal * (q b).toReal) +
          (if a = b then k * (k - 1) * l * ((p a).toReal ^ 2 * (q a).toReal) +
            k * l * (l - 1) * ((p a).toReal * (q a).toReal ^ 2) +
            k * l * ((p a).toReal * (q a).toReal) else 0) := by
      split_ifs with h
      · subst h; ring
      · ring
    simp only [hexp, sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true]
    ring
  simp only [hinner, sum_add_distrib, ← sum_mul, ← mul_sum]
  ring

/-- **Joint moment of the collision count of `x` and the cross-collision count**: with
`t = ∑ a, p(a) q(a)` and `v = ∑ a, p(a)² q(a)`, it is
`k (k - 1) (k - 2) l ‖p‖₂² t / 2 + k (k - 1) l v`. -/
theorem sum_sum_iid_mul_collisionCount_mul_crossCollisionCount :
    ∑ x, ∑ y, (iid p k x).toReal * (iid q l y).toReal *
        ((collisionCount x : ℝ) * crossCollisionCount x y) =
      k * (k - 1) * (k - 2) / 2 * l * collisionProbability p *
          ∑ a, (p a).toReal * (q a).toReal +
        k * (k - 1) * l * ∑ a, (p a).toReal ^ 2 * (q a).toReal := by
  have h (x : Fin k → α) (y : Fin l → α) : (collisionCount x : ℝ) * crossCollisionCount x y =
      ∑ a, ((collisionCount x : ℝ) * occurrenceCount x a) * occurrenceCount y a := by
    sum_ring [crossCollisionCount_eq_sum]
  simp only [h]
  rw [sum_sum_mul_sum]
  sum_ring [sum_iid_mul_collisionCount_mul_occurrenceCount, sum_iid_mul_occurrenceCount]

/-- **Joint moment of the cross-collision count and the collision count of `y`**: with
`t = ∑ a, p(a) q(a)` and `u = ∑ a, p(a) q(a)²`, it is
`k l (l - 1) (l - 2) ‖q‖₂² t / 2 + k l (l - 1) u`. -/
theorem sum_sum_iid_mul_crossCollisionCount_mul_collisionCount :
    ∑ x, ∑ y, (iid p k x).toReal * (iid q l y).toReal *
        ((crossCollisionCount x y : ℝ) * collisionCount y) =
      k * (l * (l - 1) * (l - 2) / 2) * collisionProbability q *
          ∑ a, (p a).toReal * (q a).toReal +
        k * (l * (l - 1)) * ∑ a, (p a).toReal * (q a).toReal ^ 2 := by
  rw [show ∑ x, ∑ y, (iid p k x).toReal * (iid q l y).toReal *
        ((crossCollisionCount x y : ℝ) * collisionCount y) =
      ∑ y, ∑ x, (iid q l y).toReal * (iid p k x).toReal *
        ((collisionCount y : ℝ) * crossCollisionCount y x) by
    sum_ring [crossCollisionCount_eq_sum],
    sum_sum_iid_mul_collisionCount_mul_crossCollisionCount q p l k]
  sum_ring

end Moments

end Cslib.Probability.PMF
