/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Conical.Tensor
import CslibFrontier.Computability.Communication.Conical.Certificate
import Mathlib.Algebra.Order.Group.Indicator

/-!
# Fractional partitions under a gadget lift

A communication partition assigns nonnegative weights to labeled rectangles and has total
weight one at each input, including outside the promise. On promised inputs at least
`1 - ε` of the weight must give valid answers. For each outer input `z`, `valid z` is the set
of rectangle indices whose labels are accepted. Several indices may carry the same label.

## Main results

* `HasSplit.partition` converts any such communication partition into a fractional query
  partition of the outer relation with the same error. The squared query cost at price
  `L` per fixed coordinate is at most the total communication weight.
* `HasSplit.cover_overlap` bounds the cost of a fractional cover in terms of its
  average multiplicity, with no normalization condition.

This is an original application of the conical expansion.
-/

public section

namespace Cslib.Communication.Conical

open Finset
open scoped BigOperators

variable {X Y : Type} [Fintype X] [Fintype Y] {G : X → Y → Bool} {L : ℝ}
    {n : ℕ} {ι : Type*}

omit [Fintype X] [Fintype Y] in
private theorem rect_indicator (A : Set X) (B : Set Y) (w : ℝ) (x : X) (y : Y) :
    (A ×ˢ B).indicator (fun _ => w) (x, y) =
      w * (A.indicator (fun _ => (1 : ℝ)) x * B.indicator (fun _ => (1 : ℝ)) y) := by
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [hx, hy]

private theorem weighted_profile (u : ι → (Fin n → X) → ℝ) (v : ι → (Fin n → Y) → ℝ)
    (w : ι → ℝ) (s : Finset ι) (z : Fin n → Bool) :
    (∑ j ∈ s, w j * profile G (u j) (v j) z) =
      𝔼 x, 𝔼 y, (∏ i, if G (x i) (y i) = z i then (2 : ℝ) else 0) *
        ∑ j ∈ s, w j * (u j x * v j y) := by
  simp only [profile, mul_expect, ← expect_sum_comm, mul_sum, mul_assoc, mul_left_comm]

variable [Fintype ι]

private theorem weighted_cost
    {u : ι → X → ℝ} {v : ι → Y → ℝ} {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hu : ∀ j x, u j x ^ 2 = u j x) (hv : ∀ j y, v j y ^ 2 = v j y) :
    (∑ j, w j * (Real.sqrt (𝔼 x, u j x ^ 2) * Real.sqrt (𝔼 y, v j y ^ 2))) ≤
      Real.sqrt (∑ j, w j) * Real.sqrt (𝔼 x, 𝔼 y, ∑ j, w j * (u j x * v j y)) := by
  let μ (j : ι) := (𝔼 x, u j x ^ 2) * (𝔼 y, v j y ^ 2)
  have hμ (j) : 0 ≤ μ j :=
    mul_nonneg (expect_nonneg fun _ _ => sq_nonneg _) (expect_nonneg fun _ _ => sq_nonneg _)
  have htotal : (∑ j, w j * μ j) = 𝔼 x, 𝔼 y, ∑ j, w j * (u j x * v j y) := by
    simp only [μ, Fintype.expect_mul_expect, hu, hv]
    simp only [mul_expect, ← expect_sum_comm]
  have hcs := Real.sum_sqrt_mul_sqrt_le (g := fun j => w j * μ j) univ hw
    (fun j => mul_nonneg (hw j) (hμ j))
  rw [htotal] at hcs
  refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) hcs
  rw [Real.sqrt_mul (hw j), ← mul_assoc (Real.sqrt (w j)), Real.mul_self_sqrt (hw j)]
  unfold μ
  rw [Real.sqrt_mul (expect_nonneg fun _ _ => sq_nonneg _)]

/-- A fractional cover of just the fiber over `b` must pay at least `L ^ (2*d)`
in total weight times mean multiplicity. In particular a disjoint cover of the fiber,
with rectangles disjoint on the whole input space, needs at least `L ^ (2*d)`
rectangles. More generally a cover of multiplicity at most `t` loses a factor of `t`. -/
theorem HasSplit.cover_overlap (h : HasSplit G L) (hL : 1 ≤ L)
    (hbal : ∀ e : Bool, (𝔼 x, 𝔼 y, if G x y = e then (2 : ℝ) else 0) = 1)
    {d : ℕ} {b : Fin n → Bool} {P : (Fin n → Bool) → Prop}
    (hd : ∀ S : Finset (Fin n), (∀ z, (∀ i ∈ S, z i = b i) → P z) → d ≤ S.card)
    (A : ι → Set (Fin n → X)) (B : ι → Set (Fin n → Y))
    (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hsound : ∀ j, ∀ x ∈ A j, ∀ y ∈ B j, P (fun i => G (x i) (y i)))
    (hcover : ∀ x y, (fun i => G (x i) (y i)) = b →
      1 ≤ ∑ j, (A j ×ˢ B j).indicator (fun _ => w j) (x, y)) :
    (L ^ d) ^ 2 ≤ (∑ j, w j) * (𝔼 x, 𝔼 y, ∑ j, (A j ×ˢ B j).indicator
      (fun _ => w j) (x, y)) := by
  let u (j : ι) := (A j).indicator (fun _ => (1 : ℝ))
  let v (j : ι) := (B j).indicator (fun _ => (1 : ℝ))
  have hrect (j x y) :
      (A j ×ˢ B j).indicator (fun _ => w j) (x, y) = w j * (u j x * v j y) :=
    rect_indicator _ _ _ _ _
  simp_rw [hrect] at hcover ⊢
  have hu (j) : ∀ x, 0 ≤ u j x := Set.indicator_nonneg fun _ _ => zero_le_one
  have hv (j) : ∀ y, 0 ≤ v j y := Set.indicator_nonneg fun _ _ => zero_le_one
  have hsum := h.pow_le_sum_of_cover hL hbal hd
    (u := fun j x => w j * u j x) (v := v) (fun j x => mul_nonneg (hw j) (hu j x)) hv
    (fun j x y hne => hsound j x (by by_contra hx; simp [u, hx] at hne) y
      (by by_contra hy; simp [v, hy] at hne))
    (fun x y he => by simpa only [mul_assoc] using hcover x y he)
  have h0 := pow_nonneg (zero_le_one.trans hL) d
  have hw' := sum_nonneg (s := univ) fun j _ => hw j
  apply (Real.le_sqrt h0 (mul_nonneg hw' (expect_nonneg fun x _ => expect_nonneg fun y _ =>
    sum_nonneg fun j _ => mul_nonneg (hw j) (mul_nonneg (hu j x) (hv j y))))).mp
  rw [Real.sqrt_mul hw']
  refine hsum.trans (le_trans ?_ (weighted_cost (u := u) (v := v) hw ?_ ?_))
  · refine le_of_eq (sum_congr rfl fun j _ => ?_)
    simp only [mul_pow, ← mul_expect, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hw j), mul_assoc]
  · intro j x
    by_cases hx : x ∈ A j <;> simp [u, hx]
  · intro j y
    by_cases hy : y ∈ B j <;> simp [v, hy]

/-- Lift the lower bound on a fractional query partition to a communication partition.
The query weights retain the original label of each rectangle. The statement is at the
level of feasible solutions, so it needs no assumption that either optimum is attained. -/
theorem HasSplit.partition (h : HasSplit G L) (hL : 0 ≤ L)
    (hbal : ∀ e : Bool, (𝔼 x, 𝔼 y, if G x y = e then (2 : ℝ) else 0) = 1)
    (D : Set (Fin n → Bool)) (valid : (Fin n → Bool) → Finset ι) (ε : ℝ)
    (A : ι → Set (Fin n → X)) (B : ι → Set (Fin n → Y))
    (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hnorm : ∀ x y, (∑ j, (A j ×ˢ B j).indicator (fun _ => w j) (x, y)) = 1)
    (hsucc : ∀ x y, (fun i => G (x i) (y i)) ∈ D →
      1 - ε ≤ ∑ j ∈ valid (fun i => G (x i) (y i)),
        (A j ×ˢ B j).indicator (fun _ => w j) (x, y)) :
    ∃ c : ι → (Fin n → Option Bool) → ℝ, (∀ j τ, 0 ≤ c j τ) ∧
      (∀ z, (∑ j, ∑ τ, c j τ * subcube τ z) = 1) ∧
      (∀ z ∈ D, 1 - ε ≤ ∑ j ∈ valid z, ∑ τ, c j τ * subcube τ z) ∧
      (∑ j, ∑ τ, L ^ width τ * c j τ) ^ 2 ≤ ∑ j, w j := by
  classical
  obtain ⟨_, _⟩ := nonempty_of_mass_one (hbal true)
  let u (j : ι) := (A j).indicator (fun _ => (1 : ℝ))
  let v (j : ι) := (B j).indicator (fun _ => (1 : ℝ))
  have hrect (j x y) :
      (A j ×ˢ B j).indicator (fun _ => w j) (x, y) = w j * (u j x * v j y) :=
    rect_indicator _ _ _ _ _
  simp_rw [hrect] at hnorm hsucc
  choose c hc heq hcost using fun j => h.tensor hL (u := u j) (v := v j)
    (Set.indicator_nonneg fun _ _ => zero_le_one)
    (Set.indicator_nonneg fun _ _ => zero_le_one)
  have hsum (s : Finset ι) (z : Fin n → Bool) :
      (∑ j ∈ s, ∑ τ, w j * c j τ * subcube τ z) =
        𝔼 x, 𝔼 y, (∏ i, if G (x i) (y i) = z i then (2 : ℝ) else 0) *
          ∑ j ∈ s, w j * (u j x * v j y) := by
    rw [← weighted_profile]
    simp only [heq, mul_sum, mul_assoc]
  refine ⟨fun j τ => w j * c j τ, fun j τ => mul_nonneg (hw j) (hc j τ), ?_, ?_, ?_⟩
  · intro z
    rw [hsum]
    simpa only [hnorm, profile, mul_one] using profile_one hbal z
  · intro z hz
    have he : 1 - ε = (1 - ε) * profile G (fun _ => 1) (fun _ => 1) z := by
      rw [profile_one hbal z, mul_one]
    rw [hsum, he]
    simp only [profile, mul_one, mul_expect]
    refine expect_le_expect fun x _ => expect_le_expect fun y _ => ?_
    rw [mul_comm (1 - ε), prod_ite_zero]
    split
    · next he =>
        have heq : (fun i => G (x i) (y i)) = z := funext fun i => he i (mem_univ i)
        apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => zero_le_two)
        simpa only [heq] using hsucc x y (heq.symm ▸ hz)
    · simp
  · apply (Real.le_sqrt (sum_nonneg fun j _ => sum_nonneg fun τ _ =>
      mul_nonneg (pow_nonneg hL _) (mul_nonneg (hw j) (hc j τ))) (sum_nonneg fun j _ => hw j)).mp
    have hcost' := weighted_cost (u := u) (v := v) hw
    have hnorm' : (𝔼 x, 𝔼 y, ∑ j, w j * (u j x * v j y)) = 1 := by
      simp only [hnorm, Fintype.expect_one]
    rw [hnorm', Real.sqrt_one, mul_one] at hcost'
    refine le_trans ?_ (hcost' ?_ ?_)
    · refine sum_le_sum fun j _ => ?_
      simpa only [mul_sum, mul_left_comm] using mul_le_mul_of_nonneg_left (hcost j) (hw j)
    · intro j x
      by_cases hx : x ∈ A j <;> simp [u, hx]
    · intro j y
      by_cases hy : y ∈ B j <;> simp [v, hy]

end Cslib.Communication.Conical
