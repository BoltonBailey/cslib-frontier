/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Primary

/-!
# Expectations, indicators, and the second-moment transfer inequality

Defines expectation (`Cslib.Polyhedra.Hirsch.Layer.Law.mean`) and `{0, 1}`-valued event indicators
(`Cslib.Polyhedra.Hirsch.Layer.Law.ind`) with respect to a finite probability law `Law Ω`, proves
linearity and monotonicity identities, and establishes the Cauchy-Schwarz probability transfer
inequality `Cslib.Polyhedra.Hirsch.Layer.Law.transfer` used to derive conditional pin-tail bounds.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Law.mean`: expectation `∑ x, p.mass x * f x` under `p`.
* `Cslib.Polyhedra.Hirsch.Layer.Law.ind`: real-valued `{0, 1}` indicator of a proposition.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Law.ind_nonneg`, `Cslib.Polyhedra.Hirsch.Layer.Law.ind_mul`,
  `Cslib.Polyhedra.Hirsch.Layer.Law.ind_sq`: basic algebraic properties of `ind`.
* `Cslib.Polyhedra.Hirsch.Layer.Law.mean_mono`, `Cslib.Polyhedra.Hirsch.Layer.Law.mean_congr`,
  `Cslib.Polyhedra.Hirsch.Layer.Law.eq_prob`, `Cslib.Polyhedra.Hirsch.Layer.Law.mean_ind`,
  `Cslib.Polyhedra.Hirsch.Layer.Law.mean_const`, `Cslib.Polyhedra.Hirsch.Layer.Law.mean_scale`,
  `Cslib.Polyhedra.Hirsch.Layer.Law.mean_sum`: monotonicity, linearity, and indicator-probability
  identities for `mean`.
* `Cslib.Polyhedra.Hirsch.Layer.Law.transfer`: second-moment probability transfer inequality
  `u ^ 2 * p.prob bad ≤ C * p.prob e` from kernel lower and correlation upper bounds.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Mean` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer.Law

variable {Ω I : Type*} [Fintype Ω] (p : Law Ω)

open Classical in
/-- Expectation `∑ x, p.mass x * f x` of a real-valued function `f` under `p`. -/
def mean (f : Ω → ℝ) := ∑ x, p.mass x * f x

open Classical in
/-- Real-valued `{0, 1}` indicator of a proposition `a`. -/
def ind (a : Prop) : ℝ := if a then 1 else 0

open Classical in
/-- The indicator `ind a` is always nonnegative. -/
theorem ind_nonneg (a : Prop) : 0 ≤ ind a := by unfold ind; split <;> norm_num

open Classical in
/-- The product of two indicators is the indicator of their conjunction. -/
@[simp] theorem ind_mul (a b : Prop) : ind a * ind b = ind (a ∧ b) := by
  by_cases h : a <;> simp [ind, h]

open Classical in
/-- Squaring an indicator leaves it unchanged. -/
@[simp] theorem ind_sq (a : Prop) : ind a ^ 2 = ind a := by rw [pow_two, ind_mul, and_self]

open Classical in
/-- Expectation is monotone with respect to pointwise inequality. -/
theorem mean_mono {f g : Ω → ℝ} (hh : ∀ x, f x ≤ g x) : p.mean f ≤ p.mean g :=
  Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hh x) (p.nonneg x))

open Classical in
/-- Pointwise equal functions have equal expectations under `p`. -/
theorem mean_congr {f g : Ω → ℝ} (hh : ∀ x, f x = g x) : p.mean f = p.mean g :=
    congrArg p.mean (funext hh)

open Classical in
/-- Pointwise equivalent events have equal probabilities under `p`. -/
theorem eq_prob {e f : Ω → Prop} (hh : ∀ x, e x ↔ f x) : p.prob e = p.prob f :=
  congrArg p.prob (funext fun x => propext (hh x))

open Classical in
/-- The expectation of an event's indicator equals its probability. -/
@[simp] theorem mean_ind (e : Ω → Prop) : p.mean (fun x => ind (e x)) = p.prob e := by
  simp [mean, ind, prob, mul_ite]

open Classical in
/-- The expectation of a constant function equals that constant. -/
@[simp] theorem mean_const (a : ℝ) : p.mean (fun _ => a) = a := by
  simp [mean, ← Finset.sum_mul, p.total]

open Classical in
/-- Expectation distributes over pointwise addition. -/
private theorem mean_add (f g : Ω → ℝ) : p.mean (fun x => f x + g x) = p.mean f + p.mean g := by
  simp [mean, mul_add, Finset.sum_add_distrib]

open Classical in
/-- Expectation commutes with left scalar multiplication. -/
theorem mean_scale (a : ℝ) (f : Ω → ℝ) : p.mean (fun x => a * f x) = a * p.mean f := by
  simp [mean, mul_left_comm, Finset.mul_sum]

open Classical in
/-- Expectation commutes with finite sums. -/
theorem mean_sum (s : Finset I) (f : I → Ω → ℝ) :
    p.mean (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, p.mean (f i) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]

open Classical in
/-- Fubini's theorem for iterated expectations under the same finite law `p`. -/
private theorem mean_comm (f : Ω → Ω → ℝ) : p.mean (fun x => p.mean (f x)) =
    p.mean (fun y => p.mean (fun x => f x y)) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

open Classical in
/-- Swaps the order of expectation for a weighted kernel `a y * f x y`. -/
private theorem mean_kernel (a : Ω → ℝ) (f : Ω → Ω → ℝ) :
    p.mean (fun y => a y * p.mean (fun x => f x y)) =
      p.mean (fun x => p.mean (fun y => a y * f x y)) := by
  rw [p.mean_comm (fun x y => a y * f x y)]
  simp only [mean_scale]

open Classical in
/-- Upper bound on the expectation of `f` restricted to an event `e` where `f ≤ a`. -/
private theorem restricted_le {e : Ω → Prop} {f : Ω → ℝ} {a : ℝ} (hh : ∀ x, e x → f x ≤ a) :
    p.mean (fun x => ind (e x) * f x) ≤ a * p.prob e := by
  rw [← mean_ind, ← mean_scale]
  exact p.mean_mono fun x => by by_cases h : e x <;> simp [ind, h, hh]

open Classical in
/-- Lower bound on the expectation of `f` restricted to an event `e` where `a ≤ f`. -/
private theorem restricted_ge {e : Ω → Prop} {f : Ω → ℝ} {a : ℝ} (hh : ∀ x, e x → a ≤ f x) :
    a * p.prob e ≤ p.mean (fun x => ind (e x) * f x) := by
  rw [← mean_ind, ← mean_scale]
  exact p.mean_mono fun x => by by_cases h : e x <;> simp [ind, h, hh]

open Classical in
/-- Second-moment transfer inequality: if every `x` in `bad` has kernel correlation at least `u`
with event `e` and average kernel overlap at most `C` over `bad`, then
`u ^ 2 * p.prob bad ≤ C * p.prob e`. -/
theorem transfer (bad e : Ω → Prop) (kernel : Ω → Ω → ℝ) {u C : ℝ} (hu : 0 < u) (hc : 0 < C)
    (lower : ∀ x, bad x → u ≤ p.mean (fun y => ind (e y) * kernel x y))
    (upper : ∀ x, bad x →
      p.mean (fun z => ind (bad z) * p.mean (fun y => kernel x y * kernel z y)) ≤ C) :
    u ^ 2 * p.prob bad ≤ C * p.prob e := by
  let F := fun y => p.mean (fun x => ind (bad x) * kernel x y)
  have aux : ∀ a : Ω → ℝ, p.mean (fun y => a y * F y) =
      p.mean (fun x => ind (bad x) * p.mean (fun y => a y * kernel x y)) := by
    intro a
    unfold F
    rw [mean_kernel]
    apply p.mean_congr
    intro x
    rw [← mean_scale]
    exact p.mean_congr (fun _ => by ring)
  have h₁ : u * p.prob bad ≤ p.mean (fun y => ind (e y) * F y) := by
    rw [aux]
    exact p.restricted_ge lower
  have h₂ : p.mean (fun y => F y * F y) ≤ C * p.prob bad := by
    rw [aux]
    apply p.restricted_le
    intro x hx
    simp_rw [mul_comm (F _) (kernel _ _)]
    rw [aux]
    exact upper x hx
  have hb :=
    p.mean_mono (fun y => show 2 * u * C*(ind (e y) * F y) ≤ u ^ 2 * (F y * F y) + C ^ 2 *
      ind (e y) by
    by_cases he : e y <;> simp only [ind, he, ↓reduceIte] <;> nlinarith [sq_nonneg (u * F y - C),
      sq_nonneg (u * F y)])
  rw [mean_scale, mean_add, mean_scale, mean_scale, mean_ind] at hb
  apply le_of_mul_le_mul_left _ hc
  linarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2 * u * C by positivity),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg u)]

end Cslib.Polyhedra.Hirsch.Layer.Law
