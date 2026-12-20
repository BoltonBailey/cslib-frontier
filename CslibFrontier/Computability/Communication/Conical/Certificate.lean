/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Conical.Tensor
import Mathlib.Algebra.Order.Group.Indicator

/-!
# Lifting certificate width to rectangle covers

The outer predicate `P` specifies the strings where a particular answer is allowed. It can
include strings outside a promise. Fix a string `b` where the answer must be given. A set of
coordinates certifies the answer at `b` if every string agreeing with `b` there satisfies `P`.

## Main results

* `HasSplit.pow_mul_profile_le` bounds the mass on one fiber of any nonnegative product
  vanishing on forbidden fibers. Every positive term contributing at `b` certifies the answer.
* `HasSplit.pow_le_sum_of_cover` gives the resulting lower bound for a sum of products.
* `HasSplit.pow_le_card_of_cover` lifts a lower bound on certificate width to the number of
  rectangles in a cover of that fiber. Overlap is unrestricted.

These results are original consequences of the conical expansion.
-/

public section

namespace Cslib.Communication.Conical

open Finset
open scoped BigOperators

variable {X Y : Type} [Fintype X] [Fintype Y] {G : X → Y → Bool} {L : ℝ}
    {n d : ℕ} {b : Fin n → Bool} {P : (Fin n → Bool) → Prop}

/-- A nonnegative product supported on allowed inputs can charge the fiber of `b` only
through subcubes of width at least the certificate lower bound `d`. -/
theorem HasSplit.pow_mul_profile_le (h : HasSplit G L) (hL : 1 ≤ L)
    (hd : ∀ S : Finset (Fin n), (∀ z, (∀ i ∈ S, z i = b i) → P z) → d ≤ S.card)
    {u : (Fin n → X) → ℝ} {v : (Fin n → Y) → ℝ}
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y)
    (hs : ∀ x y, u x * v y ≠ 0 → P (fun i => G (x i) (y i))) :
    L ^ d * profile G u v b ≤ Real.sqrt (𝔼 x, u x ^ 2) * Real.sqrt (𝔼 y, v y ^ 2) := by
  have hzero (z : Fin n → Bool) (hz : ¬ P z) : profile G u v z = 0 := by
    refine expect_eq_zero fun x _ => expect_eq_zero fun y _ => ?_
    rw [mul_assoc, prod_ite_zero]
    split
    · next he =>
        have heq : (fun i => G (x i) (y i)) = z := funext fun i => he i (mem_univ i)
        have huv : u x * v y = 0 := by
          by_contra hne
          exact hz (heq ▸ hs x y hne)
        rw [huv, mul_zero]
    · exact zero_mul _
  obtain ⟨c, hc, hsum, hcost⟩ := h.tensor (zero_le_one.trans hL) hu hv
  rw [hsum b, mul_sum]
  refine le_trans (sum_le_sum fun τ _ => ?_) hcost
  have hnn := hc τ
  by_cases hτ : ∀ i, τ i = none ∨ τ i = some (b i)
  · rw [subcube, ite_eq_left hτ, mul_one]
    by_cases he : c τ = 0
    · simp [he]
    apply mul_le_mul_of_nonneg_right _ hnn
    refine pow_le_pow_right₀ hL (hd _ fun z hz => ?_)
    have hag : ∀ i, τ i = none ∨ τ i = some (z i) := by
      intro i
      rcases hτ i with hi | hi
      · exact Or.inl hi
      · exact Or.inr ((hz i (mem_filter.mpr ⟨mem_univ i, by simp [hi]⟩)).symm ▸ hi)
    by_contra hn
    have hle : c τ * subcube τ z ≤ profile G u v z := by
      rw [hsum z]
      refine single_le_sum (f := fun σ => c σ * subcube σ z)
        (fun σ _ => mul_nonneg (hc σ) ?_) (mem_univ τ)
      unfold subcube
      split <;> simp
    rw [subcube, ite_eq_left hag, mul_one, hzero z hn] at hle
    exact he (le_antisymm hle hnn)
  · rw [subcube, ite_eq_right hτ, mul_zero, mul_zero]
    exact mul_nonneg (pow_nonneg (zero_le_one.trans hL) _) hnn

variable {ι : Type*} [Fintype ι]

/-- The constant product has unit mass on every fiber of a balanced gadget, in every arity. -/
theorem profile_one (hbal : ∀ e : Bool, (𝔼 x, 𝔼 y, if G x y = e then (2 : ℝ) else 0) = 1)
    (z : Fin n → Bool) : profile G (fun _ => 1) (fun _ => 1) z = 1 := by
  induction n with
  | zero => simp [profile]
  | succ n ih =>
    rw [← Fin.cons_self_tail z, profile_cons]
    simpa only [profile, mul_one, hbal] using ih (Fin.tail z)

/-- A sum of nonnegative products covering one fiber to weight at least one and supported on
allowed fibers pays at least `L ^ d` in products of normalized Euclidean norms. -/
theorem HasSplit.pow_le_sum_of_cover (h : HasSplit G L) (hL : 1 ≤ L)
    (hbal : ∀ e : Bool, (𝔼 x, 𝔼 y, if G x y = e then (2 : ℝ) else 0) = 1)
    (hd : ∀ S : Finset (Fin n), (∀ z, (∀ i ∈ S, z i = b i) → P z) → d ≤ S.card)
    {u : ι → (Fin n → X) → ℝ} {v : ι → (Fin n → Y) → ℝ}
    (hu : ∀ j x, 0 ≤ u j x) (hv : ∀ j y, 0 ≤ v j y)
    (hs : ∀ j x y, u j x * v j y ≠ 0 → P (fun i => G (x i) (y i)))
    (hcover : ∀ x y, (fun i => G (x i) (y i)) = b → 1 ≤ ∑ j, u j x * v j y) :
    L ^ d ≤ ∑ j, Real.sqrt (𝔼 x, u j x ^ 2) * Real.sqrt (𝔼 y, v j y ^ 2) := by
  have hone : 1 ≤ ∑ j, profile G (u j) (v j) b := by
    rw [← profile_one hbal b]
    simp only [profile, ← expect_sum_comm]
    refine expect_le_expect fun x _ => expect_le_expect fun y _ => ?_
    simp only [mul_one, mul_assoc, ← mul_sum, prod_ite_zero]
    split
    · next he =>
        exact le_mul_of_one_le_right (prod_nonneg fun _ _ => zero_le_two)
          (hcover x y (funext fun i => he i (mem_univ i)))
    · simp
  refine le_trans (le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hL) _) hone) ?_
  rw [mul_sum]
  exact sum_le_sum fun j _ => h.pow_mul_profile_le hL hd (hu j) (hv j) (hs j)

/-- Unit mass of one fiber already witnesses that both gadget alphabets are inhabited. -/
theorem nonempty_of_mass_one
    (h : (𝔼 x, 𝔼 y, if G x y = true then (2 : ℝ) else 0) = 1) : Nonempty X ∧ Nonempty Y := by
  obtain ⟨x, _, hx⟩ := exists_ne_zero_of_expect_ne_zero (h.trans_ne one_ne_zero)
  obtain ⟨y, _, _⟩ := exists_ne_zero_of_expect_ne_zero hx
  exact ⟨⟨x⟩, ⟨y⟩⟩

/-- A lower bound `d` on the width of every certificate for `P` at `b` forces at least `L ^ d`
rectangles to cover the fiber of `b` without hitting any fiber outside `P`. -/
theorem HasSplit.pow_le_card_of_cover (h : HasSplit G L) (hL : 1 ≤ L)
    (hbal : ∀ e : Bool, (𝔼 x, 𝔼 y, if G x y = e then (2 : ℝ) else 0) = 1)
    (hd : ∀ S : Finset (Fin n), (∀ z, (∀ i ∈ S, z i = b i) → P z) → d ≤ S.card)
    (A : ι → Set (Fin n → X)) (B : ι → Set (Fin n → Y))
    (hsound : ∀ j, ∀ x ∈ A j, ∀ y ∈ B j, P (fun i => G (x i) (y i)))
    (hcover : ∀ x y, (fun i => G (x i) (y i)) = b → ∃ j, x ∈ A j ∧ y ∈ B j) :
    L ^ d ≤ (Fintype.card ι : ℝ) := by
  obtain ⟨_, _⟩ := nonempty_of_mass_one (hbal true)
  let u (j : ι) := (A j).indicator (fun _ => (1 : ℝ))
  let v (j : ι) := (B j).indicator (fun _ => (1 : ℝ))
  have hu (j) : ∀ x, 0 ≤ u j x := Set.indicator_nonneg fun _ _ => zero_le_one
  have hv (j) : ∀ y, 0 ≤ v j y := Set.indicator_nonneg fun _ _ => zero_le_one
  have hs (j x y) (hne : u j x * v j y ≠ 0) : P (fun i => G (x i) (y i)) := by
    apply hsound j x _ y
    · by_contra hy
      simp [v, hy] at hne
    · by_contra hx
      simp [u, hx] at hne
  have hcov (x y) (he : (fun i => G (x i) (y i)) = b) : 1 ≤ ∑ j, u j x * v j y := by
    obtain ⟨j, hj, hj'⟩ := hcover x y he
    have hle := single_le_sum (s := univ) (f := fun i => u i x * v i y)
      (fun i _ => mul_nonneg (hu i x) (hv i y)) (mem_univ j)
    simpa only [u, v, Set.indicator_of_mem hj, Set.indicator_of_mem hj', one_mul] using hle
  refine (h.pow_le_sum_of_cover hL hbal hd hu hv hs hcov).trans ?_
  have hnorm {α : Type} [Fintype α] [Nonempty α] (S : Set α) :
      Real.sqrt (𝔼 a, S.indicator (fun _ => (1 : ℝ)) a ^ 2) ≤ 1 := by
    refine Real.sqrt_le_one.mpr (expect_le univ_nonempty fun a _ => ?_)
    by_cases ha : a ∈ S <;> simp [ha]
  calc
    _ ≤ ∑ _j : ι, (1 : ℝ) := by
      refine sum_le_sum fun j _ => ?_
      rw [← one_mul (1 : ℝ)]
      exact mul_le_mul (hnorm (A j)) (hnorm (B j)) (Real.sqrt_nonneg _) zero_le_one
    _ = _ := by simp

end Cslib.Communication.Conical
