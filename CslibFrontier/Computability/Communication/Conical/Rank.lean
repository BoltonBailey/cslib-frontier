/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Conical.Tensor
import CslibFrontier.Computability.Communication.Conical.Certificate
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# Conical expansions from nonnegative factorizations

This original argument converts a nonnegative factorization into a weighted expansion of the
matrix's output profile. Cauchy–Schwarz introduces the square root of the number of terms.
Their squared masses sum to at most the squared mass of the matrix by nonnegativity.

## Main results

* `HasSplit.matrix_expansion` proves the bound for any given finite factorization.
* `HasSplit.lift_expansion` expresses it directly on the outer cube for a balanced gadget.
* `truncation_error` bounds the loss from dropping all terms above a width cutoff.
* `HasSplit.pow_mul_sq_le_card_mul_of_approx_width` bounds the number of factors even
  when their sum only approximates the lift entrywise.
* `HasSplit.pow_mul_sq_le_card_mul_of_width` specializes this bound to exact lifts.
-/

public section

namespace Cslib.Communication.Conical

open Finset
open scoped BigOperators

variable {X Y : Type} [Fintype X] [Fintype Y] {G : X → Y → Bool} {L : ℝ} {n : ℕ}

/-- The mean of a matrix against the density for output `z`. For a balanced gadget this is
the uniform mean on the fiber over `z`. -/
@[expose] noncomputable def matrixProfile (G : X → Y → Bool)
    (M : (Fin n → X) → (Fin n → Y) → ℝ) (z : Fin n → Bool) : ℝ :=
  𝔼 x, 𝔼 y, (∏ i, if G (x i) (y i) = z i then (2 : ℝ) else 0) * M x y

variable {R : Type*} [Fintype R]

private theorem factor_budget {u : R → X → ℝ} {v : R → Y → ℝ}
    (hu : ∀ j x, 0 ≤ u j x) (hv : ∀ j y, 0 ≤ v j y) :
    (∑ j, Real.sqrt (𝔼 x, u j x ^ 2) * Real.sqrt (𝔼 y, v j y ^ 2)) ≤
      Real.sqrt (Fintype.card R : ℝ) *
        Real.sqrt (𝔼 x, 𝔼 y, (∑ j, u j x * v j y) ^ 2) := by
  let a (j : R) := 𝔼 x, 𝔼 y, (u j x * v j y) ^ 2
  have ha (j : R) : 0 ≤ a j :=
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _
  calc
    _ = ∑ j, Real.sqrt (1 : ℝ) * Real.sqrt (a j) := by
      refine sum_congr rfl fun j _ => ?_
      simp only [a, mul_pow, ← mul_expect, ← expect_mul, Real.sqrt_one, one_mul]
      rw [Real.sqrt_mul (expect_nonneg fun _ _ => sq_nonneg _)]
    _ ≤ Real.sqrt (∑ _j : R, (1 : ℝ)) * Real.sqrt (∑ j, a j) :=
      Real.sum_sqrt_mul_sqrt_le univ (fun _ => zero_le_one) ha
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
      simp only [a, ← expect_sum_comm]
      refine expect_le_expect fun x _ => expect_le_expect fun y _ => ?_
      exact sum_sq_le_sq_sum_of_nonneg fun j _ => mul_nonneg (hu j x) (hv j y)

variable {u : R → (Fin n → X) → ℝ} {v : R → (Fin n → Y) → ℝ}

/-- A factorization with nonnegative factors bounds the cost of expanding the matrix profile.
The index type may be empty, in which case the matrix vanishes. -/
theorem HasSplit.matrix_expansion (h : HasSplit G L) (hL : 0 ≤ L)
    {M : (Fin n → X) → (Fin n → Y) → ℝ}
    (hu : ∀ j x, 0 ≤ u j x) (hv : ∀ j y, 0 ≤ v j y)
    (hfac : ∀ x y, M x y = ∑ j, u j x * v j y) :
    ∃ c : (Fin n → Option Bool) → ℝ, (∀ τ, 0 ≤ c τ) ∧
      (∀ z, matrixProfile G M z = ∑ τ, c τ * subcube τ z) ∧
      (∑ τ, L ^ width τ * c τ) ≤
        Real.sqrt (Fintype.card R : ℝ) * Real.sqrt (𝔼 x, 𝔼 y, M x y ^ 2) := by
  choose c hc heq hcost using fun j => h.tensor hL (hu j) (hv j)
  refine ⟨fun τ => ∑ j, c j τ, fun τ => sum_nonneg fun j _ => hc j τ, ?_, ?_⟩
  · intro z
    simp only [matrixProfile, hfac, mul_sum, expect_sum_comm, sum_mul]
    rw [sum_comm (s := (univ : Finset (Fin n → Option Bool)))]
    simp only [← heq, profile, mul_assoc]
  · simp only [hfac, mul_sum]
    rw [sum_comm]
    exact (sum_le_sum fun j _ => hcost j).trans (factor_budget hu hv)

/-- A balanced gadget reproduces the outer function on every fiber. -/
theorem matrixProfile_lift
    (hbal : ∀ e : Bool, (𝔼 x, 𝔼 y, if G x y = e then (2 : ℝ) else 0) = 1)
    (f : (Fin n → Bool) → ℝ) (z : Fin n → Bool) :
    matrixProfile G (fun x y => f (fun i => G (x i) (y i))) z = f z := by
  calc
    _ = profile G (fun _ => 1) (fun _ => 1) z * f z := by
      simp only [matrixProfile, profile, mul_one, expect_mul]
      refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => ?_
      rw [prod_ite_zero]
      split
      · next hz =>
          rw [show (fun i => G (x i) (y i)) = z from funext fun i => hz i (mem_univ i)]
      · simp
    _ = _ := by rw [profile_one hbal, one_mul]

/-- Averaging the density for a uniformly chosen word returns the unconditioned mean.
This identity holds even for a gadget with unequal fibers. -/
theorem expect_matrixProfile (G : X → Y → Bool)
    (M : (Fin n → X) → (Fin n → Y) → ℝ) :
    (𝔼 z, matrixProfile G M z) = 𝔼 x, 𝔼 y, M x y := by
  unfold matrixProfile
  rw [expect_comm]
  refine expect_congr rfl fun x _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun y _ => ?_
  rw [← expect_mul, Fintype.expect_eq_sum_div_card]
  simp [prod_ite_zero, ← funext_iff]

/-- A nonnegative factorization of a lift through a balanced gadget gives an exact expansion
of the outer function with cost bounded using its own uniform second moment. -/
theorem HasSplit.lift_expansion (h : HasSplit G L) (hL : 0 ≤ L)
    (hbal : ∀ e : Bool, (𝔼 x, 𝔼 y, if G x y = e then (2 : ℝ) else 0) = 1)
    {f : (Fin n → Bool) → ℝ}
    (hu : ∀ j x, 0 ≤ u j x) (hv : ∀ j y, 0 ≤ v j y)
    (hfac : ∀ x y, f (fun i => G (x i) (y i)) = ∑ j, u j x * v j y) :
    ∃ c : (Fin n → Option Bool) → ℝ, (∀ τ, 0 ≤ c τ) ∧
      (∀ z, f z = ∑ τ, c τ * subcube τ z) ∧
      (∑ τ, L ^ width τ * c τ) ≤
        Real.sqrt (Fintype.card R : ℝ) * Real.sqrt (𝔼 z, f z ^ 2) := by
  obtain ⟨c, hc, heq, hcost⟩ :=
    h.matrix_expansion hL (M := fun x y => f (fun i => G (x i) (y i))) hu hv hfac
  refine ⟨c, hc, fun z => (matrixProfile_lift hbal f z).symm.trans (heq z), ?_⟩
  rw [← expect_matrixProfile G] at hcost
  simpa only [matrixProfile_lift hbal (fun z => f z ^ 2)] using hcost

/-- The width-weighted cost controls the total mass of the terms of width at least `d`. -/
theorem sum_ge_width_le (hL : 1 ≤ L) {c : (Fin n → Option Bool) → ℝ}
    (hc : ∀ τ, 0 ≤ c τ) (d : ℕ) :
    L ^ d * (∑ τ with d ≤ width τ, c τ) ≤ ∑ τ, L ^ width τ * c τ := by
  rw [mul_sum, sum_filter]
  refine sum_le_sum fun τ _ => ?_
  split
  · next hτ => exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hτ) (hc τ)
  · exact mul_nonneg (pow_nonneg (zero_le_one.trans hL) _) (hc τ)

/-- Truncating an expansion to widths below `d` approximates the function from below
with uniform error at most `K / L ^ d`, where `K` is any bound on its weighted cost. -/
theorem truncation_error (hL : 1 ≤ L) {c : (Fin n → Option Bool) → ℝ}
    {f : (Fin n → Bool) → ℝ} {K : ℝ} (hc : ∀ τ, 0 ≤ c τ)
    (heq : ∀ z, f z = ∑ τ, c τ * subcube τ z)
    (hcost : (∑ τ, L ^ width τ * c τ) ≤ K) (d : ℕ) (z : Fin n → Bool) :
    f z - (∑ τ with width τ < d, c τ * subcube τ z) ∈ Set.Icc 0 (K / L ^ d) := by
  have htail : f z - (∑ τ with width τ < d, c τ * subcube τ z) =
      ∑ τ with d ≤ width τ, c τ * subcube τ z := by
    apply sub_eq_of_eq_add'
    rw [heq]
    simpa only [not_lt] using (sum_filter_add_sum_filter_not univ
      (fun τ => width τ < d) (fun τ => c τ * subcube τ z)).symm
  rw [htail]
  constructor
  · refine sum_nonneg fun τ _ => mul_nonneg (hc τ) ?_
    unfold subcube
    split <;> simp
  · apply le_trans _ ((le_div_iff₀ (pow_pos (zero_lt_one.trans_le hL) d)).mpr
      (by rw [mul_comm]; exact (sum_ge_width_le hL hc d).trans hcost))
    refine sum_le_sum fun τ _ => mul_le_of_le_one_right (hc τ) ?_
    unfold subcube
    split <;> simp

/-- Taking a profile preserves pointwise order on matrices. -/
theorem matrixProfile_mono {M N : (Fin n → X) → (Fin n → Y) → ℝ}
    (hle : ∀ x y, M x y ≤ N x y) (z : Fin n → Bool) :
    matrixProfile G M z ≤ matrixProfile G N z := by
  refine expect_le_expect fun x _ => expect_le_expect fun y _ =>
    mul_le_mul_of_nonneg_left (hle x y) (prod_nonneg fun i _ => ?_)
  split <;> simp

/-- Entrywise approximation of a lift gives uniform approximation on the outer cube. -/
theorem abs_sub_matrixProfile_le
    (hbal : ∀ e : Bool, (𝔼 x, 𝔼 y, if G x y = e then (2 : ℝ) else 0) = 1)
    {f : (Fin n → Bool) → ℝ} {M : (Fin n → X) → (Fin n → Y) → ℝ} {ξ : ℝ}
    (herr : ∀ x y, |f (fun i => G (x i) (y i)) - M x y| ≤ ξ) (z : Fin n → Bool) :
    |f z - matrixProfile G M z| ≤ ξ := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_comm, ← matrixProfile_lift hbal (fun t => f t - ξ) z]
    exact matrixProfile_mono (fun x y => sub_le_comm.mp (abs_sub_le_iff.mp (herr x y)).1) z
  · rw [sub_le_iff_le_add, ← matrixProfile_lift hbal (fun t => ξ + f t) z]
    exact matrixProfile_mono
      (fun x y => sub_le_iff_le_add.mp (abs_sub_le_iff.mp (herr x y)).2) z

/-- The root mean square of an entrywise approximation is at most that of the outer function
plus the approximation error. The conclusion is squared to match the rank bound. -/
private theorem expect_sq_le_of_approx_lift
    (hbal : ∀ e : Bool, (𝔼 x, 𝔼 y, if G x y = e then (2 : ℝ) else 0) = 1)
    {f : (Fin n → Bool) → ℝ} {M : (Fin n → X) → (Fin n → Y) → ℝ} {ξ : ℝ}
    (hξ : 0 ≤ ξ) (herr : ∀ x y, |f (fun i => G (x i) (y i)) - M x y| ≤ ξ) :
    (𝔼 x, 𝔼 y, M x y ^ 2) ≤ (Real.sqrt (𝔼 z, f z ^ 2) + ξ) ^ 2 := by
  calc
    _ ≤ 𝔼 x : Fin n → X, 𝔼 y : Fin n → Y, (|f (fun i => G (x i) (y i))| + ξ) ^ 2 := by
      refine expect_le_expect fun x _ => expect_le_expect fun y _ => sq_le_sq.mpr ?_
      rw [abs_of_nonneg (add_nonneg (abs_nonneg _) hξ)]
      have h := abs_sub_le (0 : ℝ) (f (fun i => G (x i) (y i))) (M x y)
      simp only [zero_sub, abs_neg] at h
      exact h.trans (add_le_add_right (herr x y) _)
    _ = 𝔼 z, (|f z| + ξ) ^ 2 := by
      rw [← expect_matrixProfile G]
      simp only [matrixProfile_lift hbal (fun z => (|f z| + ξ) ^ 2)]
    _ ≤ _ := by
      have hmean : (𝔼 z, |f z|) ≤ Real.sqrt (𝔼 z, f z ^ 2) := by
        apply Real.le_sqrt_of_sq_le
        simpa only [sq_abs] using sq_expect_le_expect_sq univ (fun z => |f z|)
      simp only [add_sq, sq_abs, expect_add_distrib, ← expect_mul, ← mul_expect,
        Fintype.expect_const, Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)]
      exact add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmean (by simp)) hξ) _) _

/-- A width lower bound at uniform error `δ` forces many factors in any nonnegative
factorization approximating the lift entrywise to error `ξ ≤ δ`. -/
theorem HasSplit.pow_mul_sq_le_card_mul_of_approx_width (h : HasSplit G L) (hL : 1 ≤ L)
    (hbal : ∀ e : Bool, (𝔼 x, 𝔼 y, if G x y = e then (2 : ℝ) else 0) = 1)
    {f : (Fin n → Bool) → ℝ} {M : (Fin n → X) → (Fin n → Y) → ℝ}
    {δ ξ : ℝ} {d : ℕ} (hξ : 0 ≤ ξ) (hδ : ξ ≤ δ)
    (hwidth : ∀ c : (Fin n → Option Bool) → ℝ, (∀ τ, 0 ≤ c τ) →
      ∃ z, δ ≤ |f z - ∑ τ with width τ < d, c τ * subcube τ z|)
    (hu : ∀ j x, 0 ≤ u j x) (hv : ∀ j y, 0 ≤ v j y)
    (hfac : ∀ x y, M x y = ∑ j, u j x * v j y)
    (herr : ∀ x y, |f (fun i => G (x i) (y i)) - M x y| ≤ ξ) :
    L ^ (2 * d) * (δ - ξ) ^ 2 ≤
      (Fintype.card R : ℝ) * (Real.sqrt (𝔼 z, f z ^ 2) + ξ) ^ 2 := by
  obtain ⟨c, hc, heq, hcost⟩ := h.matrix_expansion (zero_le_one.trans hL) hu hv hfac
  obtain ⟨z, hz⟩ := hwidth c hc
  have her := truncation_error hL hc heq hcost d z
  have hgap := hz.trans (abs_sub_le (f z) (matrixProfile G M z) _)
  rw [abs_of_nonneg her.1] at hgap
  have hp := pow_pos (zero_lt_one.trans_le hL) d
  have hbound := (le_div_iff₀ hp).mp (sub_le_iff_le_add'.mpr
    (hgap.trans (add_le_add (abs_sub_matrixProfile_le hbal herr z) her.2)))
  rw [mul_comm (δ - ξ)] at hbound
  have hs := pow_le_pow_left₀ (mul_nonneg hp.le (sub_nonneg.mpr hδ)) hbound 2
  rw [mul_pow, ← pow_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _),
    Nat.mul_comm d] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left
    (expect_sq_le_of_approx_lift hbal hξ herr) (Nat.cast_nonneg _))

/-- A uniform approximation lower bound at widths below `d` forces every nonnegative
factorization of the lift to have correspondingly many terms. The division-free statement
also applies to the zero function. -/
theorem HasSplit.pow_mul_sq_le_card_mul_of_width (h : HasSplit G L) (hL : 1 ≤ L)
    (hbal : ∀ e : Bool, (𝔼 x, 𝔼 y, if G x y = e then (2 : ℝ) else 0) = 1)
    {f : (Fin n → Bool) → ℝ} {δ : ℝ} {d : ℕ} (hδ : 0 ≤ δ)
    (hwidth : ∀ c : (Fin n → Option Bool) → ℝ, (∀ τ, 0 ≤ c τ) →
      ∃ z, δ ≤ |f z - ∑ τ with width τ < d, c τ * subcube τ z|)
    (hu : ∀ j x, 0 ≤ u j x) (hv : ∀ j y, 0 ≤ v j y)
    (hfac : ∀ x y, f (fun i => G (x i) (y i)) = ∑ j, u j x * v j y) :
    L ^ (2 * d) * δ ^ 2 ≤ (Fintype.card R : ℝ) * (𝔼 z, f z ^ 2) := by
  have hbound := h.pow_mul_sq_le_card_mul_of_approx_width hL hbal le_rfl hδ hwidth hu hv
    (M := fun x y => f (fun i => G (x i) (y i))) hfac (fun _ _ => by simp)
  simpa only [sub_zero, add_zero, Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)] using hbound

end Cslib.Communication.Conical
