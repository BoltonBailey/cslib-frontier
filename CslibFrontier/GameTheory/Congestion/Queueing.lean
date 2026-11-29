/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Congestion.Nonatomic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Price of anarchy for M/M/1 and M/G/1 queueing delay functions

In Roughgarden's topology-independent selfish routing framework ([Roughgarden2003], Sections 5.2
and 5.3), link latencies model queueing delays with capacity (expected service rate) `u > 0` and
traffic flow `x ∈ [0, u)`:

* **M/M/1 delay functions** ([Roughgarden2003], Section 5.2, p. 19):
  `mm1Latency u x = (u - x)⁻¹`, the mean delay of a single queue with Poisson arrivals at rate `x`
  and exponentially distributed service times of rate `u`.
* **M/G/1 delay functions** ([Roughgarden2003], Section 5.3, p. 20):
  `mg1Latency u σ x = 1 / u + x * (1 + σ ^ 2 * u ^ 2) / (2 * u * (u - x))`, the Pollaczek–Khinchine
  expected waiting-plus-service delay for a service-time distribution of mean `1 / u` and standard
  deviation `σ ≥ 0` (recovering `mm1Latency u x` when `σ = u⁻¹` and `x ≠ u`).

Outside `[0, u)`, Lean's real division returns `0` at `x = u` and negative values for `x > u`;
every routing theorem in this module keeps the capacity constraint `edgeFlow < u` explicit
(either edgewise or via total demand `∑ k, rate k ≤ R_max < u_min ≤ u e`).

Because neither class contains constant functions ([Roughgarden2003], Remark 5.4, p. 20), matching
lower bounds cannot use two-link Pigou networks with a constant edge. Instead, we construct
explicit single-commodity **union-of-paths** networks (`NonatomicCongestionGame.unionOfPaths`,
following [Roughgarden2003], Lemma 4.8 and Theorem 4.9, pp. 16–17) in which every edge carries the
same queueing latency function `ℓ`, giving exact `iff` characterizations of the worst-case price
of anarchy for both M/M/1 (Proposition 5.3) and arbitrary M/G/1 families
(Proposition 5.5).

## Main definitions

* `Cslib.GameTheory.mm1Latency`, `Cslib.GameTheory.mg1Latency`: M/M/1 and M/G/1 queueing latency
  functions.
* `Cslib.GameTheory.mm1Bound`, `Cslib.GameTheory.mg1Bound`: the exact price-of-anarchy bounds of
  [Roughgarden2003], Propositions 5.3 and 5.5.
* `Cslib.GameTheory.NonatomicCongestionGame.unionOfPaths`: single-commodity union of disjoint paths
  with a common edge latency function.

## Main results

* `Cslib.GameTheory.mg1Latency_inv_eq_mm1Latency`, `Cslib.GameTheory.mg1Bound_inv_eq_mm1Bound`:
  M/G/1 specializes to M/M/1 at `σ = u⁻¹`.
* `Cslib.GameTheory.mg1_pigou_ineq`, `Cslib.GameTheory.mg1_pigou_eq`,
  `Cslib.GameTheory.mm1_pigou_ineq`: exact edgewise Pigou inequalities and attainment at
  `y = u - √(u (u - x))`.
* `Cslib.GameTheory.NonatomicCongestionGame.IsWardrop.cost_le_mg1Bound_mul`,
  `Cslib.GameTheory.NonatomicCongestionGame.IsWardrop.cost_le_mg1Bound_mul_of_sum_rate_le`,
  `Cslib.GameTheory.NonatomicCongestionGame.exists_mg1_lt_cost`,
  `Cslib.GameTheory.NonatomicCongestionGame.mg1Bound_le_iff`
  ([Roughgarden2003], Proposition 5.5): exact M/G/1 price-of-anarchy upper bound and union-of-paths
  tightness.
* `Cslib.GameTheory.NonatomicCongestionGame.IsWardrop.cost_le_mm1Bound_mul`,
  `Cslib.GameTheory.NonatomicCongestionGame.IsWardrop.cost_le_mm1Bound_mul_of_sum_rate_le`,
  `Cslib.GameTheory.NonatomicCongestionGame.exists_mm1_lt_cost`,
  `Cslib.GameTheory.NonatomicCongestionGame.mm1Bound_le_iff`
  ([Roughgarden2003], Proposition 5.3): exact M/M/1 price-of-anarchy bound
  `(1 + √(u_min / (u_min - R_max))) / 2` and union-of-paths tightness.

## References

* [Roughgarden2003]
-/

public section

namespace Cslib.GameTheory

/-! ### Queueing latency functions and exact PoA bounds -/

/-- The **M/M/1 queueing delay function** with service rate (capacity) `u > 0` and arrival rate
`x ∈ [0, u)` ([Roughgarden2003], Section 5.2, p. 19): `mm1Latency u x = (u - x)⁻¹`. Outside
`[0, u)`, Lean's real inverse returns `0` at `x = u` and negative values for `x > u`; theorems
using this function assume `0 ≤ x < u`. -/
@[expose] noncomputable def mm1Latency (u x : ℝ) : ℝ :=
  (u - x)⁻¹

/-- The **M/G/1 queueing delay function** with expected service rate `u > 0`, service-time standard
deviation `σ ≥ 0`, and arrival rate `x ∈ [0, u)` ([Roughgarden2003], Section 5.3, p. 20):
`mg1Latency u σ x = 1 / u + x * (1 + σ ^ 2 * u ^ 2) / (2 * u * (u - x))`. At `σ = u⁻¹`
(exponential service times) this coincides with `mm1Latency u x` for all `x ≠ u`. Outside `[0, u)`,
Lean's real division returns `1 / u` at `x = u` and smaller values for `x > u`; theorems using this
function assume `0 ≤ x < u`. -/
@[expose] noncomputable def mg1Latency (u σ x : ℝ) : ℝ :=
  1 / u + x * (1 + σ ^ 2 * u ^ 2) / (2 * u * (u - x))

/-- The **exact M/M/1 price-of-anarchy bound** of [Roughgarden2003], Proposition 5.3 (p. 20), for
minimum capacity `u` and maximum flow/demand `r < u`: `(1 + √(u / (u - r))) / 2`. -/
@[expose] noncomputable def mm1Bound (u r : ℝ) : ℝ :=
  (1 + Real.sqrt (u / (u - r))) / 2

/-- The **exact M/G/1 price-of-anarchy bound** of [Roughgarden2003], Proposition 5.5 (p. 21), for
service rate `u`, standard deviation `σ`, and maximum flow/demand `r < u`:
`(1 + √(u / (u - r))) * (2 u + r (σ² u² - 1)) /
  (4 u + (u + r - √(u (u - r))) (σ² u² - 1))`. -/
@[expose] noncomputable def mg1Bound (u σ r : ℝ) : ℝ :=
  (1 + Real.sqrt (u / (u - r))) * (2 * u + r * (σ ^ 2 * u ^ 2 - 1)) /
    (4 * u + (u + r - Real.sqrt (u * (u - r))) * (σ ^ 2 * u ^ 2 - 1))

/-- At `σ = u⁻¹` (exponential service times), `mg1Latency` equals `mm1Latency` away from `x = u`. -/
theorem mg1Latency_inv_eq_mm1Latency {u x : ℝ} (hu : u ≠ 0) (hxu : x ≠ u) :
    mg1Latency u u⁻¹ x = mm1Latency u x := by
  have hux : u - x ≠ 0 := sub_ne_zero.2 hxu.symm
  unfold mg1Latency mm1Latency
  field_simp [hu, hux]
  ring

/-- For exponential service times (`σ = u⁻¹`), `mg1Bound` simplifies to `mm1Bound`. -/
theorem mg1Bound_inv_eq_mm1Bound {u r : ℝ} (hu : 0 < u) :
    mg1Bound u u⁻¹ r = mm1Bound u r := by
  unfold mg1Bound mm1Bound
  have h1 : (u⁻¹) ^ 2 * u ^ 2 - 1 = 0 := by
    field_simp [hu.ne']
    ring
  rw [h1]
  field_simp [hu.ne']
  ring

/-- `mm1Latency u x` is positive on `[0, u)` (in fact for all `x < u`). -/
theorem mm1Latency_pos {u x : ℝ} (hxu : x < u) : 0 < mm1Latency u x :=
  inv_pos.2 (sub_pos.2 hxu)

/-- `mg1Latency u σ x` is positive for `0 < u` and `0 ≤ x < u`. -/
theorem mg1Latency_pos {u σ x : ℝ} (hu : 0 < u) (hx : 0 ≤ x) (hxu : x < u) :
    0 < mg1Latency u σ x := by
  unfold mg1Latency
  have h1 : 0 < 1 / u := one_div_pos.2 hu
  have h2 : 0 ≤ x * (1 + σ ^ 2 * u ^ 2) / (2 * u * (u - x)) := by
    have hux : 0 < u - x := sub_pos.2 hxu
    positivity
  linarith

/-- `mm1Bound u r` is at least `1` for `0 ≤ r < u`. -/
theorem one_le_mm1Bound {u r : ℝ} (hr : 0 ≤ r) (hru : r < u) : 1 ≤ mm1Bound u r := by
  have hux : 0 < u - r := sub_pos.2 hru
  have hge : 1 ≤ u / (u - r) := (one_le_div hux).2 (by linarith)
  have hs : 1 ≤ Real.sqrt (u / (u - r)) := Real.one_le_sqrt.2 hge
  unfold mm1Bound
  linarith

/-- `mm1Bound u r` is nonincreasing in the capacity `u` (for `0 ≤ r < u₁ ≤ u₂`). -/
theorem mm1Bound_anti_left {u₁ u₂ r : ℝ} (hr : 0 ≤ r) (hru : r < u₁) (hu : u₁ ≤ u₂) :
    mm1Bound u₂ r ≤ mm1Bound u₁ r := by
  unfold mm1Bound
  have h1 : 0 < u₁ - r := sub_pos.2 hru
  have h2 : 0 < u₂ - r := by linarith
  have hfrac : u₂ / (u₂ - r) ≤ u₁ / (u₁ - r) := by
    rw [div_le_div_iff₀ h2 h1]
    nlinarith
  linarith [Real.sqrt_le_sqrt hfrac]

/-- `mm1Bound u r` is nondecreasing in the traffic bound `r` (for `r₁ ≤ r₂ < u`, `0 < u`). -/
theorem mm1Bound_mono_right {u r₁ r₂ : ℝ} (hu : 0 < u) (hr : r₁ ≤ r₂) (hr₂ : r₂ < u) :
    mm1Bound u r₁ ≤ mm1Bound u r₂ := by
  unfold mm1Bound
  have h1 : 0 < u - r₁ := by linarith
  have h2 : 0 < u - r₂ := sub_pos.2 hr₂
  have hfrac : u / (u - r₁) ≤ u / (u - r₂) :=
    div_le_div_of_nonneg_left hu.le h2 (by linarith)
  linarith [Real.sqrt_le_sqrt hfrac]

/-- Algebraic reparameterization of `mg1Bound u σ r` in terms of `s = √(u / (u - r))` and
`d = σ² u²`:
`mg1Bound u σ r = (s + 1) * ((1 + d) * s² + (1 - d)) / (2 * (1 + d) * s² + (1 - d) * (s + 1))`. -/
private theorem mg1Bound_eq_sqrt {u σ r : ℝ} (hu : 0 < u) (hr : 0 ≤ r) (hru : r < u) :
    let s := Real.sqrt (u / (u - r))
    let d := σ ^ 2 * u ^ 2
    mg1Bound u σ r =
      ((s + 1) * ((1 + d) * s ^ 2 + (1 - d))) /
        (2 * (1 + d) * s ^ 2 + (1 - d) * (s + 1)) := by
  intro s d
  have hux : 0 < u - r := sub_pos.2 hru
  have hge : 1 ≤ u / (u - r) := (one_le_div hux).2 (by linarith)
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 hge
  have hs0 : 0 < s := by linarith
  have hs2 : s ^ 2 = u / (u - r) := Real.sq_sqrt (by positivity)
  have hsqrt_prod : Real.sqrt (u * (u - r)) = u / s := by
    have hsq : (u / s) ^ 2 = u * (u - r) := by
      rw [div_pow, hs2]
      field_simp [hu.ne', hux.ne']
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hr_eq : r = u * (s ^ 2 - 1) / s ^ 2 := by
    rw [hs2]
    field_simp [hux.ne', hu.ne']
    ring
  have hd_nonneg : 0 ≤ d := by positivity
  set t := s - 1
  have ht : 0 ≤ t := sub_nonneg.2 hs1
  have hden2_pos : 0 < 2 * (1 + d) * s ^ 2 + (1 - d) * (s + 1) := by
    have heq : 2 * (1 + d) * s ^ 2 + (1 - d) * (s + 1) =
        4 + (5 + 3 * d) * t + 2 * (1 + d) * t ^ 2 := by
      simp only [t]
      ring
    rw [heq]
    positivity
  unfold mg1Bound
  change (1 + s) * (2 * u + r * (d - 1)) /
      (4 * u + (u + r - Real.sqrt (u * (u - r))) * (d - 1)) = _
  rw [hsqrt_prod, hr_eq]
  have hden1 : 4 * u + (u + u * (s ^ 2 - 1) / s ^ 2 - u / s) * (d - 1) =
      (u / s ^ 2) * (2 * (1 + d) * s ^ 2 + (1 - d) * (s + 1)) := by
    field_simp [hs0.ne']
    ring
  have hnum1 : (1 + s) * (2 * u + u * (s ^ 2 - 1) / s ^ 2 * (d - 1)) =
      (u / s ^ 2) * ((s + 1) * ((1 + d) * s ^ 2 + (1 - d))) := by
    field_simp [hs0.ne']
    ring
  rw [hnum1, hden1]
  have hus : u / s ^ 2 ≠ 0 := by positivity
  exact mul_div_mul_left _ _ hus

/-- `mg1Bound u σ r` is nondecreasing in `r` on `[0, u)` for fixed `0 < u` and `σ`. -/
theorem mg1Bound_mono_right {u σ r₁ r₂ : ℝ} (hu : 0 < u) (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (hr₂ : r₂ < u) : mg1Bound u σ r₁ ≤ mg1Bound u σ r₂ := by
  have hr₂0 : 0 ≤ r₂ := hr₁.trans hr
  rw [mg1Bound_eq_sqrt hu hr₁ (lt_of_le_of_lt hr hr₂), mg1Bound_eq_sqrt hu hr₂0 hr₂]
  set s₁ := Real.sqrt (u / (u - r₁))
  set s₂ := Real.sqrt (u / (u - r₂))
  set d := σ ^ 2 * u ^ 2
  have hd : 0 ≤ d := by positivity
  have hux₁ : 0 < u - r₁ := by linarith
  have hux₂ : 0 < u - r₂ := sub_pos.2 hr₂
  have hs₁ : 1 ≤ s₁ := Real.one_le_sqrt.2 ((one_le_div hux₁).2 (by linarith))
  have hsle : s₁ ≤ s₂ :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hu.le hux₂ (by linarith))
  set a := s₁ - 1
  set h := s₂ - s₁
  have ha : 0 ≤ a := sub_nonneg.2 hs₁
  have hh : 0 ≤ h := sub_nonneg.2 hsle
  have hs₁_eq : s₁ = 1 + a := by simp only [a]; ring
  have hs₂_eq : s₂ = 1 + a + h := by simp only [a, h]; ring
  have hden_pos : ∀ t : ℝ, 0 ≤ t →
      0 < 2 * (1 + d) * (1 + t) ^ 2 + (1 - d) * ((1 + t) + 1) := by
    intro t ht
    have heq : 2 * (1 + d) * (1 + t) ^ 2 + (1 - d) * ((1 + t) + 1) =
        4 + (5 + 3 * d) * t + 2 * (1 + d) * t ^ 2 := by ring
    rw [heq]
    positivity
  have hD₁ : 0 < 2 * (1 + d) * s₁ ^ 2 + (1 - d) * (s₁ + 1) := by
    rw [hs₁_eq]; exact hden_pos a ha
  have hD₂ : 0 < 2 * (1 + d) * s₂ ^ 2 + (1 - d) * (s₂ + 1) := by
    rw [show s₂ = 1 + (a + h) by rw [hs₂_eq]; ring]
    exact hden_pos (a + h) (add_nonneg ha hh)
  rw [div_le_div_iff₀ hD₁ hD₂]
  have hdiff :
      ((s₂ + 1) * ((1 + d) * s₂ ^ 2 + (1 - d))) * (2 * (1 + d) * s₁ ^ 2 + (1 - d) * (s₁ + 1)) -
      ((s₁ + 1) * ((1 + d) * s₁ ^ 2 + (1 - d))) * (2 * (1 + d) * s₂ ^ 2 + (1 - d) * (s₂ + 1)) =
      h * (1 + d) *
        (4 + 8 * h + 4 * h ^ 2 + 16 * a + 4 * a * h * (5 + d) + a * h ^ 2 * (5 + 3 * d) +
          4 * a ^ 2 * (5 + d) + 3 * a ^ 2 * h * (5 + 3 * d) + 2 * a ^ 2 * h ^ 2 * (1 + d) +
          2 * a ^ 3 * (5 + 3 * d) + 4 * a ^ 3 * h * (1 + d) + 2 * a ^ 4 * (1 + d)) := by
    rw [hs₁_eq, hs₂_eq]
    ring
  have hnonneg : 0 ≤ h * (1 + d) *
      (4 + 8 * h + 4 * h ^ 2 + 16 * a + 4 * a * h * (5 + d) + a * h ^ 2 * (5 + 3 * d) +
        4 * a ^ 2 * (5 + d) + 3 * a ^ 2 * h * (5 + 3 * d) + 2 * a ^ 2 * h ^ 2 * (1 + d) +
        2 * a ^ 3 * (5 + 3 * d) + 4 * a ^ 3 * h * (1 + d) + 2 * a ^ 4 * (1 + d)) := by
    positivity
  linarith

/-- `mg1Bound u σ r` is at least `1` for `0 < u` and `0 ≤ r < u`. -/
theorem one_le_mg1Bound {u σ r : ℝ} (hu : 0 < u) (hr : 0 ≤ r) (hru : r < u) :
    1 ≤ mg1Bound u σ r := by
  have h0 : mg1Bound u σ 0 = 1 := by
    rw [mg1Bound_eq_sqrt hu le_rfl hu]
    simp only [sub_zero, div_self hu.ne', Real.sqrt_one, one_pow, mul_one]
    have hden : 2 * (1 + σ ^ 2 * u ^ 2) + (1 - σ ^ 2 * u ^ 2) * (1 + 1) = 4 := by ring
    have hnum : (1 + 1) * (1 + σ ^ 2 * u ^ 2 + (1 - σ ^ 2 * u ^ 2)) = 4 := by ring
    rw [hnum, hden]
    norm_num
  rw [← h0]
  exact mg1Bound_mono_right hu le_rfl hr hru

/-- Decomposition of `mg1Latency` into a constant term plus a positive multiple of `mm1Latency`. -/
private theorem mg1Latency_decomp {u σ z : ℝ} (hu : u ≠ 0) (hzu : z ≠ u) :
    mg1Latency u σ z =
      (1 - (1 + σ ^ 2 * u ^ 2) / 2) / u + ((1 + σ ^ 2 * u ^ 2) / 2) / (u - z) := by
  have hux : u - z ≠ 0 := sub_ne_zero.2 hzu.symm
  unfold mg1Latency
  field_simp [hu, hux]
  ring

/-- Sum-of-squares identity for the M/M/1 Pigou denominator:
`y / (u - y) + (x - y) / (u - x)` equals
`2 * (√(u / (u - x)) - 1) + (u - y - √(u (u - x)))² / ((u - y)(u - x))`. -/
private theorem mm1_denom_identity {u x y : ℝ} (hu : 0 < u) (hxu : x < u) (hyu : y < u) :
    y / (u - y) + (x - y) / (u - x) =
      2 * (Real.sqrt (u / (u - x)) - 1) +
        (u - y - Real.sqrt (u * (u - x))) ^ 2 / ((u - y) * (u - x)) := by
  have hux : 0 < u - x := sub_pos.2 hxu
  have huy : 0 < u - y := sub_pos.2 hyu
  set s := Real.sqrt (u / (u - x))
  have hs0 : 0 < s := Real.sqrt_pos.2 (div_pos hu hux)
  have hs2 : s ^ 2 = u / (u - x) := Real.sq_sqrt (div_nonneg hu.le hux.le)
  have hprod : Real.sqrt (u * (u - x)) = u / s := by
    have hsq : (u / s) ^ 2 = u * (u - x) := by
      rw [div_pow, hs2]
      field_simp [hu.ne', hux.ne']
    rw [← hsq, Real.sqrt_sq (by positivity)]
  rw [hprod]
  have hux_eq : u - x = u / s ^ 2 := by
    rw [hs2]
    field_simp [hu.ne', hux.ne']
  have hx_eq : x = u - u / s ^ 2 := by linarith
  rw [hx_eq]
  have hsub : u - (u - u / s ^ 2) = u / s ^ 2 := by ring
  rw [hsub]
  field_simp [hu.ne', huy.ne', hs0.ne']
  ring

/-- **Exact M/G/1 Pigou identity with explicit sum-of-squares remainder**:
for `0 < u`, `0 ≤ x < u`, and `y < u`,
`mg1Bound u σ x * (y * mg1Latency u σ y + (x - y) * mg1Latency u σ x) - x * mg1Latency u σ x`
equals a nonnegative square vanishing precisely at `y = u - √(u (u - x))`. -/
private theorem mg1_pigou_diff {u σ x y : ℝ} (hu : 0 < u) (hx : 0 ≤ x) (hxu : x < u)
    (hyu : y < u) :
    mg1Bound u σ x * (y * mg1Latency u σ y + (x - y) * mg1Latency u σ x) -
        x * mg1Latency u σ x =
      mg1Bound u σ x * ((1 + σ ^ 2 * u ^ 2) / 2) *
        ((u - y - Real.sqrt (u * (u - x))) ^ 2 / ((u - y) * (u - x))) := by
  have hux : 0 < u - x := sub_pos.2 hxu
  have huy : 0 < u - y := sub_pos.2 hyu
  set s := Real.sqrt (u / (u - x))
  set d := σ ^ 2 * u ^ 2
  set κ := (1 + d) / 2
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 ((one_le_div hux).2 (by linarith))
  have hs0 : 0 < s := by linarith
  have hs2 : s ^ 2 = u / (u - x) := Real.sq_sqrt (div_nonneg hu.le hux.le)
  have hden_split : y * mg1Latency u σ y + (x - y) * mg1Latency u σ x =
      ((1 - κ) / u) * x + κ * (y / (u - y) + (x - y) / (u - x)) := by
    rw [mg1Latency_decomp hu.ne' hyu.ne, mg1Latency_decomp hu.ne' hxu.ne]
    simp only [κ, d]
    ring
  rw [hden_split, mm1_denom_identity hu hxu hyu]
  have hbase : mg1Bound u σ x * (((1 - κ) / u) * x + κ * (2 * (s - 1))) =
      x * mg1Latency u σ x := by
    rw [mg1Bound_eq_sqrt hu hx hxu, mg1Latency_decomp hu.ne' hxu.ne]
    change ((s + 1) * ((1 + d) * s ^ 2 + (1 - d))) /
        (2 * (1 + d) * s ^ 2 + (1 - d) * (s + 1)) *
        (((1 - κ) / u) * x + κ * (2 * (s - 1))) =
      x * ((1 - κ) / u + κ / (u - x))
    have hux_eq : u - x = u / s ^ 2 := by
      rw [hs2]
      field_simp [hu.ne', hux.ne']
    have hx_eq : x = u * (s ^ 2 - 1) / s ^ 2 := by
      rw [hs2]
      field_simp [hu.ne', hux.ne']
      ring
    have hd : 0 ≤ d := by positivity
    have hD_pos : 0 < 2 * (1 + d) * s ^ 2 + (1 - d) * (s + 1) := by
      have ht : 0 ≤ s - 1 := sub_nonneg.2 hs1
      have heq : 2 * (1 + d) * s ^ 2 + (1 - d) * (s + 1) =
          4 + (5 + 3 * d) * (s - 1) + 2 * (1 + d) * (s - 1) ^ 2 := by ring
      rw [heq]; positivity
    rw [hux_eq, hx_eq]
    simp only [κ]
    rw [div_mul_eq_mul_div, div_eq_iff hD_pos.ne']
    field_simp [hu.ne', hs0.ne']
    ring
  calc mg1Bound u σ x *
        (((1 - κ) / u) * x +
          κ * (2 * (s - 1) + (u - y - Real.sqrt (u * (u - x))) ^ 2 / ((u - y) * (u - x)))) -
        x * mg1Latency u σ x
      = mg1Bound u σ x * (((1 - κ) / u) * x + κ * (2 * (s - 1))) - x * mg1Latency u σ x +
          mg1Bound u σ x * κ * ((u - y - Real.sqrt (u * (u - x))) ^ 2 / ((u - y) * (u - x))) := by
        ring
    _ = mg1Bound u σ x * κ * ((u - y - Real.sqrt (u * (u - x))) ^ 2 / ((u - y) * (u - x))) := by
        rw [hbase, sub_self, zero_add]

/-- **Edgewise M/G/1 Pigou inequality**: for `0 < u`, `0 ≤ x < u`, and `y < u`,
`x * mg1Latency u σ x ≤ mg1Bound u σ x * (y * mg1Latency u σ y + (x - y) * mg1Latency u σ x)`. -/
theorem mg1_pigou_ineq {u σ x y : ℝ} (hu : 0 < u) (hx : 0 ≤ x) (hxu : x < u) (hyu : y < u) :
    x * mg1Latency u σ x ≤
      mg1Bound u σ x * (y * mg1Latency u σ y + (x - y) * mg1Latency u σ x) := by
  have hdiff := mg1_pigou_diff (σ := σ) hu hx hxu hyu
  have hux : 0 < u - x := sub_pos.2 hxu
  have huy : 0 < u - y := sub_pos.2 hyu
  have hb : 0 ≤ mg1Bound u σ x := (zero_le_one).trans (one_le_mg1Bound hu hx hxu)
  have hrem : 0 ≤ mg1Bound u σ x * ((1 + σ ^ 2 * u ^ 2) / 2) *
      ((u - y - Real.sqrt (u * (u - x))) ^ 2 / ((u - y) * (u - x))) := by
    positivity
  linarith

/-- **Attainment of the M/G/1 Pigou inequality**: at `y = u - √(u (u - x)) ∈ [0, x]`, the
edgewise inequality `mg1_pigou_ineq` holds with equality. -/
theorem mg1_pigou_eq {u σ x : ℝ} (hu : 0 < u) (hx : 0 ≤ x) (hxu : x < u) :
    let y := u - Real.sqrt (u * (u - x))
    0 ≤ y ∧ y ≤ x ∧
      x * mg1Latency u σ x =
        mg1Bound u σ x * (y * mg1Latency u σ y + (x - y) * mg1Latency u σ x) := by
  intro y
  have hux : 0 < u - x := sub_pos.2 hxu
  have hsq_le : u * (u - x) ≤ u ^ 2 := by nlinarith
  have hsqrt_le : Real.sqrt (u * (u - x)) ≤ u :=
    calc Real.sqrt (u * (u - x)) ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = u := Real.sqrt_sq hu.le
  have hsq_ge : (u - x) ^ 2 ≤ u * (u - x) := by nlinarith
  have hsqrt_ge : u - x ≤ Real.sqrt (u * (u - x)) :=
    calc u - x = Real.sqrt ((u - x) ^ 2) := (Real.sqrt_sq hux.le).symm
      _ ≤ Real.sqrt (u * (u - x)) := Real.sqrt_le_sqrt hsq_ge
  have hyu : y < u := by
    have hpos : 0 < Real.sqrt (u * (u - x)) := Real.sqrt_pos.2 (mul_pos hu hux)
    linarith
  have hdiff := mg1_pigou_diff (σ := σ) hu hx hxu hyu
  have hzero : u - y - Real.sqrt (u * (u - x)) = 0 := by simp only [y]; ring
  rw [hzero] at hdiff
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero] at hdiff
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Edgewise M/M/1 Pigou inequality**: for `0 ≤ x < u` and `y < u`,
`x * mm1Latency u x ≤ mm1Bound u x * (y * mm1Latency u y + (x - y) * mm1Latency u x)`. -/
theorem mm1_pigou_ineq {u x y : ℝ} (hx : 0 ≤ x) (hxu : x < u) (hyu : y < u) :
    x * mm1Latency u x ≤
      mm1Bound u x * (y * mm1Latency u y + (x - y) * mm1Latency u x) := by
  have hu : 0 < u := lt_of_le_of_lt hx hxu
  have h := mg1_pigou_ineq (σ := u⁻¹) hu hx hxu hyu
  rwa [mg1Latency_inv_eq_mm1Latency hu.ne' hxu.ne, mg1Latency_inv_eq_mm1Latency hu.ne' hyu.ne,
    mg1Bound_inv_eq_mm1Bound hu] at h

namespace NonatomicCongestionGame

/-! ### Upper bounds on the price of anarchy for M/G/1 and M/M/1 networks -/

section UpperBounds

variable {K P E : Type*} [Fintype P] [DecidableEq E] {G : NonatomicCongestionGame K P E}

/-- Every edge flow of a feasible flow is bounded by the sum of all commodity demand rates. -/
theorem IsFeasible.edgeFlow_le_sum_rate [Fintype K] [DecidableEq K] {f : P → ℝ}
    (hf : G.IsFeasible f) (e : E) :
    G.edgeFlow f e ≤ ∑ k : K, G.rate k := by
  have hsub : G.edgeFlow f e ≤ ∑ p : P, f p :=
    Finset.sum_le_univ_sum_of_nonneg hf.1
  have hmaps : ∀ p ∈ (Finset.univ : Finset P), G.commodity p ∈ (Finset.univ : Finset K) :=
    fun _ _ => Finset.mem_univ _
  have hsum : ∑ p : P, f p = ∑ k : K, G.rate k := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    exact Finset.sum_congr rfl fun k _ => hf.2 k
  linarith

/-- From a Wardrop equilibrium `f` and an edgewise Pigou inequality with edge factors
`0 < B e ≤ α`, `G.cost f ≤ α * G.cost g`. -/
private theorem IsWardrop.cost_le_mul_of_edgeFlow_mul_le [DecidableEq K] [Finite E]
    {f g : P → ℝ} {α : ℝ} (B : E → ℝ) (hf : G.IsWardrop f) (hg : G.IsFeasible g)
    (hBpos : ∀ e, 0 < B e) (hBα : ∀ e, B e ≤ α)
    (hlat0 : ∀ e, 0 ≤ G.latency e (G.edgeFlow f e))
    (hedge : ∀ e : E,
      G.edgeFlow f e * G.latency e (G.edgeFlow f e) ≤
        B e * (G.edgeFlow g e * G.latency e (G.edgeFlow g e) +
          (G.edgeFlow f e - G.edgeFlow g e) * G.latency e (G.edgeFlow f e))) :
    G.cost f ≤ α * G.cost g := by
  have := Fintype.ofFinite E
  rw [G.cost_eq_sum_edgeFlow, G.cost_eq_sum_edgeFlow]
  rcases isEmpty_or_nonempty E with hE | hne
  · simp
  obtain ⟨e₀⟩ := hne
  have hα0 : 0 ≤ α := (hBpos e₀).le.trans (hBα e₀)
  have hvi := hf.cost_le_sum_mul_pathLatency hg
  simp only [pathLatency] at hvi
  rw [G.sum_mul_sum_resources g, G.cost_eq_sum_edgeFlow] at hvi
  have hsum : ∑ e : E, G.edgeFlow f e * G.latency e (G.edgeFlow f e) ≤
      ∑ e : E, α * (G.edgeFlow g e * G.latency e (G.edgeFlow g e) +
        (G.edgeFlow f e - G.edgeFlow g e) * G.latency e (G.edgeFlow f e)) := by
    refine Finset.sum_le_sum fun e _ => ?_
    have hfe0 : 0 ≤ G.edgeFlow f e := Finset.sum_nonneg fun p _ => hf.1.1 p
    have hnum0 : 0 ≤ G.edgeFlow f e * G.latency e (G.edgeFlow f e) := mul_nonneg hfe0 (hlat0 e)
    have hden0 : 0 ≤ G.edgeFlow g e * G.latency e (G.edgeFlow g e) +
        (G.edgeFlow f e - G.edgeFlow g e) * G.latency e (G.edgeFlow f e) := by
      nlinarith [hedge e, hBpos e]
    exact (hedge e).trans (mul_le_mul_of_nonneg_right (hBα e) hden0)
  rw [← Finset.mul_sum] at hsum
  simp only [sub_mul, add_sub_assoc', Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  nlinarith [mul_nonneg hα0 (sub_nonneg.2 hvi)]

/-- **M/G/1 price-of-anarchy upper bound (headroom form)** ([Roughgarden2003], Section 5.3):
if every edge `e` has M/G/1 latency `mg1Latency (u e) (σ e)` with `0 < u e`, `f` is a Wardrop
equilibrium with `G.edgeFlow f e ≤ R_max < u e`, `g` is a feasible flow with `G.edgeFlow g e < u e`,
and `mg1Bound (u e) (σ e) R_max ≤ α` on every edge, then `G.cost f ≤ α * G.cost g`. -/
theorem IsWardrop.cost_le_mg1Bound_mul [DecidableEq K] [Finite E]
    {u σ : E → ℝ} {R_max α : ℝ} (hR : 0 ≤ R_max) (hRu : ∀ e, R_max < u e)
    (hlat : ∀ e, G.latency e = mg1Latency (u e) (σ e))
    (hα : ∀ e, mg1Bound (u e) (σ e) R_max ≤ α)
    {f g : P → ℝ} (hf : G.IsWardrop f) (hg : G.IsFeasible g)
    (hfR : ∀ e, G.edgeFlow f e ≤ R_max) (hgu : ∀ e, G.edgeFlow g e < u e) :
    G.cost f ≤ α * G.cost g := by
  have hfe0 : ∀ e, 0 ≤ G.edgeFlow f e := fun e => Finset.sum_nonneg fun p _ => hf.1.1 p
  have hu_pos : ∀ e, 0 < u e := fun e => lt_of_le_of_lt hR (hRu e)
  have hfeu : ∀ e, G.edgeFlow f e < u e := fun e => lt_of_le_of_lt (hfR e) (hRu e)
  exact hf.cost_le_mul_of_edgeFlow_mul_le (fun e => mg1Bound (u e) (σ e) (G.edgeFlow f e)) hg
    (fun e => lt_of_lt_of_le zero_lt_one (one_le_mg1Bound (hu_pos e) (hfe0 e) (hfeu e)))
    (fun e => (mg1Bound_mono_right (hu_pos e) (hfe0 e) (hfR e) (hRu e)).trans (hα e))
    (fun e => by rw [hlat e]; exact (mg1Latency_pos (hu_pos e) (hfe0 e) (hfeu e)).le)
    (fun e => by rw [hlat e]; exact mg1_pigou_ineq (hu_pos e) (hfe0 e) (hfeu e) (hgu e))

/-- **M/G/1 price-of-anarchy upper bound under bounded total demand** ([Roughgarden2003],
Proposition 5.5, p. 21): if every edge `e` has M/G/1 latency `mg1Latency (u e) (σ e)` with
`R_max < u e`, the sum of all commodity rates is at most `R_max`, and
`mg1Bound (u e) (σ e) R_max ≤ α` on every edge, then every Wardrop equilibrium `f` costs at most
`α` times every feasible flow `g`. -/
theorem IsWardrop.cost_le_mg1Bound_mul_of_sum_rate_le [Fintype K] [DecidableEq K] [Finite E]
    {u σ : E → ℝ} {R_max α : ℝ} (hR : 0 ≤ R_max) (hRu : ∀ e, R_max < u e)
    (hlat : ∀ e, G.latency e = mg1Latency (u e) (σ e))
    (hα : ∀ e, mg1Bound (u e) (σ e) R_max ≤ α)
    (hrate : ∑ k : K, G.rate k ≤ R_max)
    {f g : P → ℝ} (hf : G.IsWardrop f) (hg : G.IsFeasible g) :
    G.cost f ≤ α * G.cost g :=
  hf.cost_le_mg1Bound_mul hR hRu hlat hα hg
    (fun e => (hf.1.edgeFlow_le_sum_rate e).trans hrate)
    (fun e => lt_of_le_of_lt ((hg.edgeFlow_le_sum_rate e).trans hrate) (hRu e))

/-- **M/M/1 price-of-anarchy upper bound (headroom form)** ([Roughgarden2003], Section 5.2):
if every edge `e` has M/M/1 latency `mm1Latency (u e)` with `u_min ≤ u e`, `0 ≤ R_max < u_min`,
`f` is a Wardrop equilibrium with `G.edgeFlow f e ≤ R_max`, and `g` is a feasible flow with
`G.edgeFlow g e < u e`, then `G.cost f ≤ mm1Bound u_min R_max * G.cost g`. -/
theorem IsWardrop.cost_le_mm1Bound_mul [DecidableEq K] [Finite E]
    {u : E → ℝ} {u_min R_max : ℝ} (hR : 0 ≤ R_max) (hRu : R_max < u_min)
    (hu : ∀ e, u_min ≤ u e) (hlat : ∀ e, G.latency e = mm1Latency (u e))
    {f g : P → ℝ} (hf : G.IsWardrop f) (hg : G.IsFeasible g)
    (hfR : ∀ e, G.edgeFlow f e ≤ R_max) (hgu : ∀ e, G.edgeFlow g e < u e) :
    G.cost f ≤ mm1Bound u_min R_max * G.cost g := by
  have hfe0 : ∀ e, 0 ≤ G.edgeFlow f e := fun e => Finset.sum_nonneg fun p _ => hf.1.1 p
  have hRue : ∀ e, R_max < u e := fun e => lt_of_lt_of_le hRu (hu e)
  have hfeu : ∀ e, G.edgeFlow f e < u e := fun e => lt_of_le_of_lt (hfR e) (hRue e)
  exact hf.cost_le_mul_of_edgeFlow_mul_le (fun e => mm1Bound (u e) (G.edgeFlow f e)) hg
    (fun e => lt_of_lt_of_le zero_lt_one (one_le_mm1Bound (hfe0 e) (hfeu e)))
    (fun e => (mm1Bound_mono_right (lt_of_le_of_lt hR (hRue e)) (hfR e) (hRue e)).trans
      (mm1Bound_anti_left hR hRu (hu e)))
    (fun e => by rw [hlat e]; exact (mm1Latency_pos (hfeu e)).le)
    (fun e => by rw [hlat e]; exact mm1_pigou_ineq (hfe0 e) (hfeu e) (hgu e))

/-- **M/M/1 price-of-anarchy upper bound** ([Roughgarden2003], Proposition 5.3, p. 20):
if every edge has M/M/1 latency `mm1Latency (u e)` with `u_min ≤ u e` and the sum of all
commodity demand rates is at most `R_max < u_min` (`0 ≤ R_max`), then every Wardrop equilibrium `f`
costs at most `(1 + √(u_min / (u_min - R_max))) / 2` times every feasible flow `g`. -/
theorem IsWardrop.cost_le_mm1Bound_mul_of_sum_rate_le [Fintype K] [DecidableEq K] [Finite E]
    {u : E → ℝ} {u_min R_max : ℝ} (hR : 0 ≤ R_max) (hRu : R_max < u_min)
    (hu : ∀ e, u_min ≤ u e) (hlat : ∀ e, G.latency e = mm1Latency (u e))
    (hrate : ∑ k : K, G.rate k ≤ R_max)
    {f g : P → ℝ} (hf : G.IsWardrop f) (hg : G.IsFeasible g) :
    G.cost f ≤ mm1Bound u_min R_max * G.cost g :=
  hf.cost_le_mm1Bound_mul hR hRu hu hlat hg
    (fun e => (hf.1.edgeFlow_le_sum_rate e).trans hrate)
    (fun e => lt_of_le_of_lt ((hg.edgeFlow_le_sum_rate e).trans hrate) (lt_of_lt_of_le hRu (hu e)))

end UpperBounds

/-! ### Union-of-paths networks and exact tightness without constant functions -/

section Tightness

/-- A single-commodity **union-of-paths network** ([Roughgarden2003], Section 4.3, p. 16):
path `0` consists of `q` edges in series, and each of the `n` parallel alternative paths
`1, ..., n` consists of `p` edges in series, all pairwise edge-disjoint and sharing the same edge
latency function `ℓ`, with total demand rate `r`. -/
@[expose] def unionOfPaths (q n p : ℕ) (ℓ : ℝ → ℝ) (r : ℝ) :
    NonatomicCongestionGame Unit (Fin (n + 1)) (Fin q ⊕ Fin n × Fin p) where
  commodity _ := ()
  resources x :=
    Fin.cases (Finset.univ.image Sum.inl)
      (fun k => Finset.univ.image fun j : Fin p => Sum.inr (k, j)) x
  rate _ := r
  latency _ := ℓ

/-- In `unionOfPaths`, all `n + 1` paths are edge-disjoint, so path `0` has latency
`q * ℓ (f 0)` and path `k.succ` has latency `p * ℓ (f k.succ)`. -/
private theorem unionOfPaths_pathLatency (q n p : ℕ) (ℓ : ℝ → ℝ) (r : ℝ) (f : Fin (n + 1) → ℝ) :
    (unionOfPaths q n p ℓ r).pathLatency f 0 = q * ℓ (f 0) ∧
      ∀ k : Fin n, (unionOfPaths q n p ℓ r).pathLatency f k.succ = p * ℓ (f k.succ) := by
  have hmem0 : ∀ (j : Fin q) (x : Fin (n + 1)),
      Sum.inl j ∈ (unionOfPaths q n p ℓ r).resources x ↔ x = 0 := by
    intro j x
    refine Fin.cases ?_ (fun k => ?_) x <;> simp [unionOfPaths]
  have hmemS : ∀ (k : Fin n) (j : Fin p) (x : Fin (n + 1)),
      Sum.inr (k, j) ∈ (unionOfPaths q n p ℓ r).resources x ↔ x = k.succ := by
    intro k j x
    refine Fin.cases ?_ (fun m => ?_) x
    · simp [unionOfPaths, Ne.symm (Fin.succ_ne_zero k)]
    · simp [unionOfPaths]
  have hef0 : ∀ j : Fin q, (unionOfPaths q n p ℓ r).edgeFlow f (Sum.inl j) = f 0 := by
    intro j
    rw [edgeFlow, Finset.filter_congr (fun x _ => hmem0 j x), Finset.filter_eq']
    simp
  have hefS : ∀ (k : Fin n) (j : Fin p),
      (unionOfPaths q n p ℓ r).edgeFlow f (Sum.inr (k, j)) = f k.succ := by
    intro k j
    rw [edgeFlow, Finset.filter_congr (fun x _ => hmemS k j x), Finset.filter_eq']
    simp
  refine ⟨?_, fun k => ?_⟩
  · change ∑ e ∈ Finset.univ.image Sum.inl, ℓ ((unionOfPaths q n p ℓ r).edgeFlow f e) = _
    rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
    simp [hef0]
  · change ∑ e ∈ Finset.univ.image (fun j : Fin p => Sum.inr (k, j)),
      ℓ ((unionOfPaths q n p ℓ r).edgeFlow f e) = _
    rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2)]
    simp [hefS]

/-- Routing all demand `r` along path `0` in `unionOfPaths q n p ℓ r` is a Wardrop equilibrium
whenever `0 ≤ r` and `q * ℓ r ≤ p * ℓ 0`. -/
private theorem unionOfPaths_isWardrop_allZero {q n p : ℕ} {ℓ : ℝ → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hlat : (q : ℝ) * ℓ r ≤ (p : ℝ) * ℓ 0) :
    let f : Fin (n + 1) → ℝ := Fin.cases r (fun _ => 0)
    (unionOfPaths q n p ℓ r).IsWardrop f := by
  intro f
  have hfeas : (unionOfPaths q n p ℓ r).IsFeasible f := by
    refine ⟨fun x => ?_, fun _ => ?_⟩
    · refine Fin.cases hr (fun _ => le_rfl) x
    · simp [unionOfPaths, Fin.sum_univ_succ, f]
  refine ⟨hfeas, fun x y _ hpos => ?_⟩
  have hx0 : x = 0 := by
    revert hpos
    refine Fin.cases (fun _ => rfl) (fun k hpos => ?_) x
    simp only [f, Fin.cases_succ] at hpos
    exact absurd hpos (lt_irrefl 0)
  subst hx0
  obtain ⟨hl0, hlS⟩ := unionOfPaths_pathLatency q n p ℓ r f
  rw [hl0]
  refine Fin.cases (by rw [hl0]) (fun k => ?_) y
  rw [hlS k]
  simpa [f] using hlat

/-- Routing `y` on path `0` and splitting `r - y` evenly across the `n` parallel paths `1, ..., n`
is feasible in `unionOfPaths q n p ℓ r` when `0 < n` and `0 ≤ y ≤ r`. -/
private theorem unionOfPaths_isFeasible_split {q n p : ℕ} {ℓ : ℝ → ℝ} {r y : ℝ}
    (hn : 0 < n) (hy : 0 ≤ y) (hyr : y ≤ r) :
    let g : Fin (n + 1) → ℝ := Fin.cases y (fun _ => (r - y) / n)
    (unionOfPaths q n p ℓ r).IsFeasible g := by
  intro g
  refine ⟨fun x => ?_, fun _ => ?_⟩
  · refine Fin.cases hy (fun _ => div_nonneg (sub_nonneg.2 hyr) (Nat.cast_nonneg n)) x
  · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    simp [unionOfPaths, Fin.sum_univ_succ, g, mul_div_cancel₀ _ hnR]

/-- Union-of-paths lower bound for any latency `ℓ` positive and right-continuous at `0`
(following [Roughgarden2003], Lemma 4.8, p. 17): every `β` strictly below the Pigou ratio
`r * ℓ r / (y * ℓ y + (r - y) * ℓ r)` is exceeded by `cost f / cost g` in a union-of-paths
network whose every edge has latency `ℓ` itself. -/
private theorem exists_unionOfPaths_lt_cost {ℓ : ℝ → ℝ} {r y β : ℝ}
    (hr : 0 < r) (hy : 0 ≤ y) (hyr : y < r)
    (hℓ0 : 0 < ℓ 0) (hℓr : ℓ 0 ≤ ℓ r) (hℓ_pos : ∀ z, 0 ≤ z → z ≤ r → 0 < ℓ z)
    (hcont : ∀ ε > 0, ∃ δ > 0, ∀ z, 0 ≤ z → z < δ → ℓ z < ℓ 0 + ε)
    (hβ : β < r * ℓ r / (y * ℓ y + (r - y) * ℓ r)) :
    ∃ (q n p : ℕ) (f g : Fin (n + 1) → ℝ),
      (unionOfPaths q n p ℓ r).IsWardrop f ∧ (unionOfPaths q n p ℓ r).IsFeasible g ∧
        0 < (unionOfPaths q n p ℓ r).cost g ∧
        β * (unionOfPaths q n p ℓ r).cost g < (unionOfPaths q n p ℓ r).cost f := by
  have hℓr_pos : 0 < ℓ r := lt_of_lt_of_le hℓ0 hℓr
  have hℓy_pos : 0 < ℓ y := hℓ_pos y hy hyr.le
  have hry_pos : 0 < r - y := sub_pos.2 hyr
  have hD_pos : 0 < y * ℓ y + (r - y) * ℓ r := by positivity
  by_cases hβ0 : β ≤ 0
  · obtain ⟨p, hp⟩ := exists_nat_gt (ℓ r / ℓ 0)
    have hlat : ((1 : ℕ) : ℝ) * ℓ r ≤ (p : ℝ) * ℓ 0 := by
      have h1 := (div_lt_iff₀ hℓ0).1 hp
      simp only [Nat.cast_one, one_mul]
      linarith
    let f : Fin (1 + 1) → ℝ := Fin.cases r (fun _ => 0)
    have hw := unionOfPaths_isWardrop_allZero (q := 1) (n := 1) (p := p) (ℓ := ℓ) hr.le hlat
    have hcost_f : (unionOfPaths 1 1 p ℓ r).cost f = r * ℓ r := by
      obtain ⟨hl0, hlS⟩ := unionOfPaths_pathLatency 1 1 p ℓ r f
      simp [cost, Fin.sum_univ_succ, hl0, hlS, f]
    have hcf_pos : 0 < (unionOfPaths 1 1 p ℓ r).cost f := by rw [hcost_f]; positivity
    refine ⟨1, 1, p, f, f, hw, hw.1, hcf_pos, ?_⟩
    have hneg : β * (unionOfPaths 1 1 p ℓ r).cost f ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hβ0 hcf_pos.le
    linarith
  · push Not at hβ0
    have hβD : β * (y * ℓ y + (r - y) * ℓ r) < r * ℓ r := (lt_div_iff₀ hD_pos).1 hβ
    set gap := r * ℓ r - β * (y * ℓ y + (r - y) * ℓ r)
    have hgap : 0 < gap := sub_pos.2 hβD
    set ε := gap / (2 * β * (r - y))
    have hε : 0 < ε := by positivity
    set c := ℓ r / ℓ 0
    have hc : 1 ≤ c := (one_le_div hℓ0).2 hℓr
    set ε₂ := ε / (2 * ℓ 0)
    have hε₂ : 0 < ε₂ := by positivity
    obtain ⟨q, hq_gt⟩ := exists_nat_gt (1 / ε₂)
    have hq_pos : 0 < q := by
      by_contra hq0
      have hq' : q = 0 := Nat.eq_zero_of_not_pos hq0
      subst hq'
      have : (0 : ℝ) < 1 / ε₂ := by positivity
      linarith
    have hqR : (0 : ℝ) < q := Nat.cast_pos.2 hq_pos
    have h1q : 1 / (q : ℝ) < ε₂ :=
      (div_lt_iff₀ hqR).2 (by linarith [(div_lt_iff₀ hε₂).1 hq_gt])
    set p : ℕ := Nat.ceil ((q : ℝ) * c)
    have hp_ge : (q : ℝ) * c ≤ (p : ℝ) := Nat.le_ceil _
    have hp_lt : (p : ℝ) < (q : ℝ) * c + 1 := Nat.ceil_lt_add_one (by positivity)
    have hlat : (q : ℝ) * ℓ r ≤ (p : ℝ) * ℓ 0 := by
      have h1 : (q : ℝ) * (ℓ r / ℓ 0) * ℓ 0 ≤ (p : ℝ) * ℓ 0 :=
        mul_le_mul_of_nonneg_right hp_ge hℓ0.le
      rwa [mul_assoc, div_mul_cancel₀ _ hℓ0.ne'] at h1
    have hpq_lt : (p : ℝ) / q < c + ε₂ := by
      rw [div_lt_iff₀ hqR]
      have : 1 < (q : ℝ) * ε₂ := by linarith [(div_lt_iff₀ hqR).1 h1q]
      linarith
    set ε₁ := ε / (2 * (c + ε₂))
    have hε₁ : 0 < ε₁ := by positivity
    obtain ⟨δ, hδ, hδ_bound⟩ := hcont ε₁ hε₁
    obtain ⟨n, hn_gt⟩ := exists_nat_gt ((r - y) / δ)
    have hn_pos : 0 < n := by
      by_contra hn0
      have hn' : n = 0 := Nat.eq_zero_of_not_pos hn0
      subst hn'
      have : (0 : ℝ) < (r - y) / δ := by positivity
      linarith
    have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
    have hz_lt : (r - y) / n < δ :=
      (div_lt_iff₀ hnR).2 (by linarith [(div_lt_iff₀ hδ).1 hn_gt])
    have hz_nonneg : 0 ≤ (r - y) / n := by positivity
    have hz_le_r : (r - y) / n ≤ r := by
      have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn_pos
      have h2 : (r - y) / n ≤ r - y := div_le_self hry_pos.le h1
      linarith
    have hℓz_lt : ℓ ((r - y) / n) < ℓ 0 + ε₁ := hδ_bound _ hz_nonneg hz_lt
    have hℓz_pos : 0 < ℓ ((r - y) / n) := hℓ_pos _ hz_nonneg hz_le_r
    let f : Fin (n + 1) → ℝ := Fin.cases r (fun _ => 0)
    let g : Fin (n + 1) → ℝ := Fin.cases y (fun _ => (r - y) / n)
    have hw := unionOfPaths_isWardrop_allZero (q := q) (n := n) (p := p) (ℓ := ℓ) hr.le hlat
    have hg := unionOfPaths_isFeasible_split (q := q) (n := n) (p := p) (ℓ := ℓ) hn_pos hy hyr.le
    obtain ⟨hlf0, hlfS⟩ := unionOfPaths_pathLatency q n p ℓ r f
    obtain ⟨hlg0, hlgS⟩ := unionOfPaths_pathLatency q n p ℓ r g
    have hcost_f : (unionOfPaths q n p ℓ r).cost f = q * (r * ℓ r) := by
      simp only [cost, Fin.sum_univ_succ, hlf0, hlfS, Fin.cases_zero, Fin.cases_succ, f, zero_mul,
        Finset.sum_const_zero, add_zero]
      ring
    have hcost_g : (unionOfPaths q n p ℓ r).cost g =
        q * (y * ℓ y + (r - y) * ((p : ℝ) / q) * ℓ ((r - y) / n)) := by
      simp only [cost, Fin.sum_univ_succ, hlg0, hlgS, Fin.cases_zero, Fin.cases_succ, g,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hqR.ne', hnR.ne']
    have hprod_lt : ((p : ℝ) / q) * ℓ ((r - y) / n) < ℓ r + ε := by
      have hpq_nonneg : 0 ≤ (p : ℝ) / q := by positivity
      have h1 : ((p : ℝ) / q) * ℓ ((r - y) / n) ≤ ((p : ℝ) / q) * (ℓ 0 + ε₁) :=
        mul_le_mul_of_nonneg_left hℓz_lt.le hpq_nonneg
      have h2 : ((p : ℝ) / q) * (ℓ 0 + ε₁) < (c + ε₂) * (ℓ 0 + ε₁) :=
        mul_lt_mul_of_pos_right hpq_lt (by positivity)
      have h3 : (c + ε₂) * (ℓ 0 + ε₁) = ℓ r + ε := by
        simp only [c, ε₁, ε₂]
        have hcε₂ : ℓ r / ℓ 0 + ε / (2 * ℓ 0) ≠ 0 := by positivity
        field_simp [hℓ0.ne', hcε₂]
        ring
      linarith
    have hp_pos : (0 : ℝ) < p := lt_of_lt_of_le (by positivity) hp_ge
    have hcg_pos : 0 < (unionOfPaths q n p ℓ r).cost g := by
      rw [hcost_g]
      positivity
    refine ⟨q, n, p, f, g, hw, hg, hcg_pos, ?_⟩
    rw [hcost_g, hcost_f]
    have hstep1 : y * ℓ y + (r - y) * ((p : ℝ) / q) * ℓ ((r - y) / n) <
        y * ℓ y + (r - y) * (ℓ r + ε) := by
      have := mul_lt_mul_of_pos_left hprod_lt hry_pos
      linarith
    have hstep2 : β * (y * ℓ y + (r - y) * (ℓ r + ε)) = r * ℓ r - gap / 2 := by
      simp only [ε, gap]
      field_simp [hβ0.ne', hry_pos.ne']
      ring
    have hstep3 : β * (y * ℓ y + (r - y) * ((p : ℝ) / q) * ℓ ((r - y) / n)) < r * ℓ r := by
      have := mul_lt_mul_of_pos_left hstep1 hβ0
      linarith
    nlinarith

/-- Right upper semicontinuity of `mg1Latency u σ` at `0`. -/
private theorem mg1Latency_right_cont_zero {u σ : ℝ} (hu : 0 < u) :
    ∀ ε > 0, ∃ δ > 0, ∀ z, 0 ≤ z → z < δ → mg1Latency u σ z < mg1Latency u σ 0 + ε := by
  intro ε hε
  set C := 1 + σ ^ 2 * u ^ 2
  have hC : 0 < C := by positivity
  refine ⟨min (u / 2) (ε * u ^ 2 / C), lt_min (half_pos hu) (by positivity), fun z hz hzd => ?_⟩
  have hzu2 : z < u / 2 := lt_of_lt_of_le hzd (min_le_left _ _)
  have hzu_eps : z < ε * u ^ 2 / C := lt_of_lt_of_le hzd (min_le_right _ _)
  have huz : u / 2 < u - z := by linarith
  have huz_pos : 0 < u - z := by linarith
  have h0 : mg1Latency u σ 0 = 1 / u := by simp [mg1Latency]
  rw [h0, mg1Latency]
  have hterm : z * C / (2 * u * (u - z)) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : z * C < ε * u ^ 2 := (lt_div_iff₀ hC).1 hzu_eps
    have h2 : ε * u ^ 2 < ε * (2 * u * (u - z)) := by
      have : u ^ 2 < 2 * u * (u - z) := by nlinarith
      exact mul_lt_mul_of_pos_left this hε
    linarith
  linarith

/-- **Union-of-paths tightness for M/G/1 queueing latencies** ([Roughgarden2003], Proposition 5.5,
p. 21): for `0 < R_max < u`, `σ : ℝ`, and every `β < mg1Bound u σ R_max`, there exists a
single-commodity union-of-paths network of rate `R_max` whose every edge has latency
`mg1Latency u σ`, a Wardrop equilibrium `f`, and a feasible flow `g` with `0 < G.cost g` and
`β * G.cost g < G.cost f`. -/
theorem exists_mg1_lt_cost {u σ R_max β : ℝ} (hR : 0 < R_max) (hRu : R_max < u)
    (hβ : β < mg1Bound u σ R_max) :
    ∃ (q n p : ℕ) (f g : Fin (n + 1) → ℝ),
      (unionOfPaths q n p (mg1Latency u σ) R_max).IsWardrop f ∧
      (unionOfPaths q n p (mg1Latency u σ) R_max).IsFeasible g ∧
      0 < (unionOfPaths q n p (mg1Latency u σ) R_max).cost g ∧
      β * (unionOfPaths q n p (mg1Latency u σ) R_max).cost g <
        (unionOfPaths q n p (mg1Latency u σ) R_max).cost f := by
  have hu : 0 < u := lt_trans hR hRu
  obtain ⟨hy0, hyR, heq⟩ := mg1_pigou_eq (σ := σ) hu hR.le hRu
  set y := u - Real.sqrt (u * (u - R_max))
  have hy_lt : y < R_max := by
    have h1 : (u - R_max) ^ 2 < u * (u - R_max) := by nlinarith
    have h2 : u - R_max < Real.sqrt (u * (u - R_max)) :=
      calc u - R_max = Real.sqrt ((u - R_max) ^ 2) := (Real.sqrt_sq (sub_pos.2 hRu).le).symm
        _ < Real.sqrt (u * (u - R_max)) := Real.sqrt_lt_sqrt (sq_nonneg _) h1
    simp only [y]
    linarith
  have hℓ0 : 0 < mg1Latency u σ 0 := mg1Latency_pos hu le_rfl hu
  have hℓr : mg1Latency u σ 0 ≤ mg1Latency u σ R_max := by
    simp only [mg1Latency, zero_mul, zero_div, add_zero]
    have hterm : 0 ≤ R_max * (1 + σ ^ 2 * u ^ 2) / (2 * u * (u - R_max)) := by
      have : 0 < u - R_max := sub_pos.2 hRu
      positivity
    linarith
  have hD_pos : 0 < y * mg1Latency u σ y + (R_max - y) * mg1Latency u σ R_max := by
    have hℓy : 0 < mg1Latency u σ y := mg1Latency_pos hu hy0 (lt_trans hy_lt hRu)
    have hℓR : 0 < mg1Latency u σ R_max := mg1Latency_pos hu hR.le hRu
    have hry : 0 < R_max - y := sub_pos.2 hy_lt
    positivity
  have hratio : mg1Bound u σ R_max =
      R_max * mg1Latency u σ R_max /
        (y * mg1Latency u σ y + (R_max - y) * mg1Latency u σ R_max) := by
    rw [eq_div_iff hD_pos.ne']
    exact heq.symm
  exact exists_unionOfPaths_lt_cost hR hy0 hy_lt hℓ0 hℓr
    (fun z hz hzr => mg1Latency_pos hu hz (lt_of_le_of_lt hzr hRu))
    (mg1Latency_right_cont_zero hu) (hratio ▸ hβ)

/-- **Exact price of anarchy for M/G/1 queueing delay functions** ([Roughgarden2003],
Proposition 5.5, p. 21): for `0 < R_max < u_min` and any collection `L` of M/G/1 parameters
`(u, σ)` with `u_min ≤ u` (vacuously for `L = ∅`), a factor `β` bounds the price of anarchy of
every multicommodity network with edge latencies in `L` and total demand at most `R_max` if and
only if `mg1Bound u σ R_max ≤ β` for every `(u, σ) ∈ L`. -/
theorem mg1Bound_le_iff {u_min R_max β : ℝ} (hR : 0 < R_max) (hRu : R_max < u_min)
    {L : Set (ℝ × ℝ)} (hL : ∀ p ∈ L, u_min ≤ p.1) :
    (∀ p ∈ L, mg1Bound p.1 p.2 R_max ≤ β) ↔
      ∀ (K P E : Type) [Fintype K] [Fintype P] [Finite E] [DecidableEq K] [DecidableEq E]
        (G : NonatomicCongestionGame K P E) (u σ : E → ℝ) (f g : P → ℝ),
        (∀ e, (u e, σ e) ∈ L) → (∀ e, G.latency e = mg1Latency (u e) (σ e)) →
        (∑ k, G.rate k ≤ R_max) → G.IsWardrop f → G.IsFeasible g →
        G.cost f ≤ β * G.cost g := by
  constructor
  · intro hβ K P E _ _ _ _ _ G u σ f g hmem hlat hrate hf hg
    exact hf.cost_le_mg1Bound_mul_of_sum_rate_le hR.le
      (fun e => lt_of_lt_of_le hRu (hL _ (hmem e))) hlat (fun e => hβ _ (hmem e)) hrate hg
  · intro hall p hp
    by_contra hlt
    obtain ⟨q, n, p', f, g, hw, hg, -, hgt⟩ :=
      exists_mg1_lt_cost (σ := p.2) hR (lt_of_lt_of_le hRu (hL p hp)) (not_le.1 hlt)
    have hbound := hall Unit (Fin (n + 1)) (Fin q ⊕ Fin n × Fin p')
      (unionOfPaths q n p' (mg1Latency p.1 p.2) R_max) (fun _ => p.1) (fun _ => p.2) f g
      (fun _ => hp) (fun _ => rfl) (by simp [unionOfPaths]) hw hg
    linarith

/-- **Union-of-paths tightness for M/M/1 queueing latencies** ([Roughgarden2003], Proposition 5.3,
p. 20): for `0 < R_max < u_min` and every `β < mm1Bound u_min R_max`, there exists a
single-commodity union-of-paths network of rate `R_max` whose every edge has latency
`mm1Latency u_min`, a Wardrop equilibrium `f`, and a feasible flow `g` with `0 < G.cost g` and
`β * G.cost g < G.cost f`. -/
theorem exists_mm1_lt_cost {u_min R_max β : ℝ} (hR : 0 < R_max) (hRu : R_max < u_min)
    (hβ : β < mm1Bound u_min R_max) :
    ∃ (q n p : ℕ) (f g : Fin (n + 1) → ℝ),
      (unionOfPaths q n p (mm1Latency u_min) R_max).IsWardrop f ∧
      (unionOfPaths q n p (mm1Latency u_min) R_max).IsFeasible g ∧
      0 < (unionOfPaths q n p (mm1Latency u_min) R_max).cost g ∧
      β * (unionOfPaths q n p (mm1Latency u_min) R_max).cost g <
        (unionOfPaths q n p (mm1Latency u_min) R_max).cost f := by
  have hu : 0 < u_min := lt_trans hR hRu
  have hβ' : β < mg1Bound u_min u_min⁻¹ R_max := by rwa [mg1Bound_inv_eq_mm1Bound hu]
  obtain ⟨q, n, p, f, g, hw, hg, hcg, hgt⟩ := exists_mg1_lt_cost hR hRu hβ'
  have hlat_eq : ∀ {h : Fin (n + 1) → ℝ},
      (unionOfPaths q n p (mg1Latency u_min u_min⁻¹) R_max).IsFeasible h →
      ∀ x, (unionOfPaths q n p (mg1Latency u_min u_min⁻¹) R_max).pathLatency h x =
        (unionOfPaths q n p (mm1Latency u_min) R_max).pathLatency h x := by
    intro h hh x
    have hle_all : ∀ z : Fin (n + 1), h z < u_min := by
      intro z
      have hz_le : h z ≤ R_max := by
        have hsum : ∑ y : Fin (n + 1), h y = R_max := by
          simpa [unionOfPaths] using hh.2 ()
        rw [← hsum]
        exact Finset.single_le_sum (fun y _ => hh.1 y) (Finset.mem_univ z)
      exact lt_of_le_of_lt hz_le hRu
    obtain ⟨hl10, hl1S⟩ := unionOfPaths_pathLatency q n p (mg1Latency u_min u_min⁻¹) R_max h
    obtain ⟨hl20, hl2S⟩ := unionOfPaths_pathLatency q n p (mm1Latency u_min) R_max h
    refine Fin.cases ?_ (fun k => ?_) x
    · rw [hl10, hl20, mg1Latency_inv_eq_mm1Latency hu.ne' (hle_all 0).ne]
    · rw [hl1S k, hl2S k, mg1Latency_inv_eq_mm1Latency hu.ne' (hle_all k.succ).ne]
  have hcost_eq : ∀ {h : Fin (n + 1) → ℝ},
      (unionOfPaths q n p (mg1Latency u_min u_min⁻¹) R_max).IsFeasible h →
      (unionOfPaths q n p (mg1Latency u_min u_min⁻¹) R_max).cost h =
        (unionOfPaths q n p (mm1Latency u_min) R_max).cost h := fun hh =>
    Finset.sum_congr rfl fun x _ => by rw [hlat_eq hh x]
  refine ⟨q, n, p, f, g, ⟨hw.1, fun x y hxy hpos => ?_⟩, hg, ?_, ?_⟩
  · rw [← hlat_eq hw.1 x, ← hlat_eq hw.1 y]
    exact hw.2 x y hxy hpos
  · rwa [← hcost_eq hg]
  · rwa [← hcost_eq hg, ← hcost_eq hw.1]

/-- **Exact price of anarchy for M/M/1 queueing delay functions** ([Roughgarden2003],
Proposition 5.3, p. 20): for `0 < R_max < u_min`, a factor `β` bounds the price of anarchy of
every multicommodity network with M/M/1 capacities at least `u_min` and total demand at most
`R_max` if and only if `(1 + √(u_min / (u_min - R_max))) / 2 ≤ β`. -/
theorem mm1Bound_le_iff {u_min R_max β : ℝ} (hR : 0 < R_max) (hRu : R_max < u_min) :
    mm1Bound u_min R_max ≤ β ↔
      ∀ (K P E : Type) [Fintype K] [Fintype P] [Finite E] [DecidableEq K] [DecidableEq E]
        (G : NonatomicCongestionGame K P E) (u : E → ℝ) (f g : P → ℝ),
        (∀ e, u_min ≤ u e) → (∀ e, G.latency e = mm1Latency (u e)) →
        (∑ k, G.rate k ≤ R_max) → G.IsWardrop f → G.IsFeasible g →
        G.cost f ≤ β * G.cost g := by
  constructor
  · intro hβ K P E _ _ _ _ _ G u f g hu hlat hrate hf hg
    have hcost := hf.cost_le_mm1Bound_mul_of_sum_rate_le hR.le hRu hu hlat hrate hg
    have hcg0 : 0 ≤ G.cost g := by
      have := Fintype.ofFinite E
      rw [G.cost_eq_sum_edgeFlow]
      refine Finset.sum_nonneg fun e _ => mul_nonneg (Finset.sum_nonneg fun p _ => hg.1 p) ?_
      rw [hlat e]
      exact (mm1Latency_pos (lt_of_le_of_lt ((hg.edgeFlow_le_sum_rate e).trans hrate)
        (lt_of_lt_of_le hRu (hu e)))).le
    exact hcost.trans (mul_le_mul_of_nonneg_right hβ hcg0)
  · intro hall
    by_contra hlt
    obtain ⟨q, n, p, f, g, hw, hg, -, hgt⟩ := exists_mm1_lt_cost hR hRu (not_le.1 hlt)
    have hbound := hall Unit (Fin (n + 1)) (Fin q ⊕ Fin n × Fin p)
      (unionOfPaths q n p (mm1Latency u_min) R_max) (fun _ => u_min) f g
      (fun _ => le_rfl) (fun _ => rfl) (by simp [unionOfPaths]) hw hg
    linarith

end Tightness

end NonatomicCongestionGame

end Cslib.GameTheory
