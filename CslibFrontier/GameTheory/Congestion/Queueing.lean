/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Congestion.InhomogeneousPigou
public import Mathlib.Analysis.Real.Sqrt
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
lower bounds cannot use two-link Pigou networks with a constant edge. Instead, we instantiate the
single-commodity **union-of-paths** construction (`NonatomicCongestionGame.unionOfPaths` and
`NonatomicCongestionGame.exists_unionOfPaths_lt_cost` from
`CslibFrontier.GameTheory.Congestion.InhomogeneousPigou`, following [Roughgarden2003], Lemma 4.8
and Theorem 4.9, pp. 16–17) with the same queueing latency function `ℓ` on every edge, giving exact
`iff` characterizations of the worst-case price of anarchy for both M/M/1 (Proposition 5.3) and
arbitrary M/G/1 families (Proposition 5.5).

## Main definitions

* `Cslib.GameTheory.mm1Latency`, `Cslib.GameTheory.mg1Latency`: M/M/1 and M/G/1 queueing latency
  functions.
* `Cslib.GameTheory.mm1Bound`, `Cslib.GameTheory.mg1Bound`: the exact price-of-anarchy bounds of
  [Roughgarden2003], Propositions 5.3 and 5.5.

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
theorem mg1Bound_inv_eq_mm1Bound {u r : ℝ} (hu : u ≠ 0) :
    mg1Bound u u⁻¹ r = mm1Bound u r := by
  unfold mg1Bound mm1Bound
  have h1 : (u⁻¹) ^ 2 * u ^ 2 - 1 = 0 := by
    field_simp [hu]
    ring
  rw [h1]
  field_simp [hu]
  ring

/-- `mm1Latency u x` is positive on `[0, u)` (in fact for all `x < u`). -/
theorem mm1Latency_pos {u x : ℝ} (hxu : x < u) : 0 < mm1Latency u x :=
  inv_pos.2 (sub_pos.2 hxu)

/-- `mg1Latency u σ x` is positive for `0 ≤ x < u`. -/
theorem mg1Latency_pos {u σ x : ℝ} (hx : 0 ≤ x) (hxu : x < u) :
    0 < mg1Latency u σ x := by
  have hu : 0 < u := lt_of_le_of_lt hx hxu
  have hux : 0 < u - x := sub_pos.2 hxu
  unfold mg1Latency
  positivity

/-- `mm1Bound u r` is at least `1` for `0 ≤ r < u`. -/
theorem one_le_mm1Bound {u r : ℝ} (hr : 0 ≤ r) (hru : r < u) : 1 ≤ mm1Bound u r := by
  have hux : 0 < u - r := sub_pos.2 hru
  have hs : 1 ≤ Real.sqrt (u / (u - r)) := Real.one_le_sqrt.2 ((one_le_div hux).2 (by linarith))
  unfold mm1Bound
  linarith

/-- `mm1Bound u r` is nonincreasing in the capacity `u` (for `0 ≤ r < u₁ ≤ u₂`). -/
theorem mm1Bound_anti_left {u₁ u₂ r : ℝ} (hr : 0 ≤ r) (hru : r < u₁) (hu : u₁ ≤ u₂) :
    mm1Bound u₂ r ≤ mm1Bound u₁ r := by
  unfold mm1Bound
  have hfrac : u₂ / (u₂ - r) ≤ u₁ / (u₁ - r) := by
    rw [div_le_div_iff₀ (by linarith) (sub_pos.2 hru)]
    nlinarith
  gcongr

/-- `mm1Bound u r` is nondecreasing in the traffic bound `r` (for `r₁ ≤ r₂ < u`, `0 < u`). -/
theorem mm1Bound_mono_right {u r₁ r₂ : ℝ} (hu : 0 < u) (hr : r₁ ≤ r₂) (hr₂ : r₂ < u) :
    mm1Bound u r₁ ≤ mm1Bound u r₂ := by
  unfold mm1Bound
  have : 0 < u - r₂ := sub_pos.2 hr₂
  gcongr

/-- Algebraic reparameterization of `mg1Bound u σ r` in terms of `s = √(u / (u - r))` and
`d = σ² u²`:
`mg1Bound u σ r = (s + 1) * ((1 + d) * s² + (1 - d)) / (2 * (1 + d) * s² + (1 - d) * (s + 1))`. -/
private theorem mg1Bound_eq_sqrt {u σ r : ℝ} (hr : 0 ≤ r) (hru : r < u) :
    let s := Real.sqrt (u / (u - r))
    let d := σ ^ 2 * u ^ 2
    mg1Bound u σ r =
      ((s + 1) * ((1 + d) * s ^ 2 + (1 - d))) /
        (2 * (1 + d) * s ^ 2 + (1 - d) * (s + 1)) := by
  intro s d
  have hu : 0 < u := lt_of_le_of_lt hr hru
  have hux : 0 < u - r := sub_pos.2 hru
  set a := Real.sqrt u
  set b := Real.sqrt (u - r)
  have ha : u = a ^ 2 := (Real.sq_sqrt hu.le).symm
  have hr_eq : r = a ^ 2 - b ^ 2 := by linarith [Real.sq_sqrt hux.le]
  have hb0 : 0 < b := Real.sqrt_pos.2 hux
  have hs : s = a / b := Real.sqrt_div hu.le _
  unfold mg1Bound
  rw [Real.sqrt_mul hu.le]
  change (1 + s) * (2 * u + r * (d - 1)) /
      (4 * u + (u + r - a * b) * (d - 1)) = _
  rw [hs, ha, hr_eq]
  have hnum1 : (1 + a / b) * (2 * a ^ 2 + (a ^ 2 - b ^ 2) * (d - 1)) =
      b ^ 2 * ((a / b + 1) * ((1 + d) * (a / b) ^ 2 + (1 - d))) := by
    field_simp [hb0.ne']
    ring
  have hden1 : 4 * a ^ 2 + (a ^ 2 + (a ^ 2 - b ^ 2) - a * b) * (d - 1) =
      b ^ 2 * (2 * (1 + d) * (a / b) ^ 2 + (1 - d) * (a / b + 1)) := by
    field_simp [hb0.ne']
    ring
  rw [hnum1, hden1]
  exact mul_div_mul_left _ _ (by positivity)

/-- `mg1Bound u σ r` is nondecreasing in `r` on `[0, u)` for fixed `u` and `σ`. -/
theorem mg1Bound_mono_right {u σ r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (hr₂ : r₂ < u) : mg1Bound u σ r₁ ≤ mg1Bound u σ r₂ := by
  have hu : 0 < u := lt_of_le_of_lt (hr₁.trans hr) hr₂
  rw [mg1Bound_eq_sqrt hr₁ (lt_of_le_of_lt hr hr₂), mg1Bound_eq_sqrt (hr₁.trans hr) hr₂]
  set s₁ := Real.sqrt (u / (u - r₁))
  set s₂ := Real.sqrt (u / (u - r₂))
  set d := σ ^ 2 * u ^ 2
  have hux₁ : 0 < u - r₁ := by linarith
  have hux₂ : 0 < u - r₂ := sub_pos.2 hr₂
  have hs₁ : 1 ≤ s₁ := Real.one_le_sqrt.2 ((one_le_div hux₁).2 (by linarith))
  have hsle : s₁ ≤ s₂ := by
    dsimp only [s₁, s₂]
    gcongr
  have hs₂ : 1 ≤ s₂ := hs₁.trans hsle
  have hd : 0 ≤ d := by positivity
  have hden_pos {s : ℝ} (hs : 1 ≤ s) : 0 < 2 * (1 + d) * s ^ 2 + (1 - d) * (s + 1) := by
    nlinarith [sq_nonneg s, mul_nonneg hd (show 0 ≤ (s - 1) * (2 * s + 1) by nlinarith)]
  rw [div_le_div_iff₀ (hden_pos hs₁) (hden_pos hs₂), ← sub_nonneg]
  have : 0 ≤ s₂ - s₁ := sub_nonneg.2 hsle
  have : 0 ≤ s₁ - 1 := sub_nonneg.2 hs₁
  have : 0 ≤ s₂ - 1 := sub_nonneg.2 hs₂
  convert (show 0 ≤ (s₂ - s₁) * (1 + d) *
      ((2 * s₁ ^ 2 * s₂ ^ 2 + s₁ * s₂ * (s₁ + s₂) + s₁ * (s₁ - 1) + s₂ * (s₂ - 1)) +
        d * (s₁ * (s₁ - 1) * (s₂ - 1) * (s₂ + 1) + s₂ * (s₂ - 1) * (s₁ - 1) * (s₁ + 1))) by
    positivity) using 1
  ring

/-- `mg1Bound u σ r` is at least `1` for `0 ≤ r < u`. -/
theorem one_le_mg1Bound {u σ r : ℝ} (hr : 0 ≤ r) (hru : r < u) :
    1 ≤ mg1Bound u σ r := by
  have hu : 0 < u := lt_of_le_of_lt hr hru
  have h0 : mg1Bound u σ 0 = 1 := by
    rw [mg1Bound_eq_sqrt le_rfl hu]
    simp only [sub_zero, div_self hu.ne', Real.sqrt_one, one_pow, mul_one]
    rw [show (1 + 1) * (1 + σ ^ 2 * u ^ 2 + (1 - σ ^ 2 * u ^ 2)) = (4 : ℝ) by ring,
      show 2 * (1 + σ ^ 2 * u ^ 2) + (1 - σ ^ 2 * u ^ 2) * (1 + 1) = (4 : ℝ) by ring]
    norm_num
  rw [← h0]
  exact mg1Bound_mono_right le_rfl hr hru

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
  rw [Real.sqrt_div hu.le, Real.sqrt_mul hu.le]
  set a := Real.sqrt u
  set b := Real.sqrt (u - x)
  have ha : u = a ^ 2 := (Real.sq_sqrt hu.le).symm
  have hx : x = a ^ 2 - b ^ 2 := by linarith [Real.sq_sqrt hux.le]
  have hb0 : 0 < b := Real.sqrt_pos.2 hux
  field_simp [huy.ne', hux.ne', hb0.ne']
  rw [ha, hx]
  ring

/-- **Exact M/G/1 Pigou identity with explicit sum-of-squares remainder**:
for `0 ≤ x < u` and `y < u`,
`mg1Bound u σ x * (y * mg1Latency u σ y + (x - y) * mg1Latency u σ x) - x * mg1Latency u σ x`
equals a nonnegative square vanishing precisely at `y = u - √(u (u - x))`. -/
private theorem mg1_pigou_diff {u σ x y : ℝ} (hx : 0 ≤ x) (hxu : x < u)
    (hyu : y < u) :
    mg1Bound u σ x * (y * mg1Latency u σ y + (x - y) * mg1Latency u σ x) -
        x * mg1Latency u σ x =
      mg1Bound u σ x * ((1 + σ ^ 2 * u ^ 2) / 2) *
        ((u - y - Real.sqrt (u * (u - x))) ^ 2 / ((u - y) * (u - x))) := by
  have hu : 0 < u := lt_of_le_of_lt hx hxu
  have hux : 0 < u - x := sub_pos.2 hxu
  set s := Real.sqrt (u / (u - x))
  set d := σ ^ 2 * u ^ 2
  set κ := (1 + d) / 2
  have hden_split : y * mg1Latency u σ y + (x - y) * mg1Latency u σ x =
      ((1 - κ) / u) * x + κ * (y / (u - y) + (x - y) / (u - x)) := by
    rw [mg1Latency_decomp hu.ne' hyu.ne, mg1Latency_decomp hu.ne' hxu.ne]
    simp only [κ, d]
    ring
  rw [hden_split, mm1_denom_identity hu hxu hyu]
  have hbase : mg1Bound u σ x * (((1 - κ) / u) * x + κ * (2 * (s - 1))) =
      x * mg1Latency u σ x := by
    rw [mg1Bound_eq_sqrt hx hxu, mg1Latency_decomp hu.ne' hxu.ne]
    change ((s + 1) * ((1 + d) * s ^ 2 + (1 - d))) /
        (2 * (1 + d) * s ^ 2 + (1 - d) * (s + 1)) *
        (((1 - κ) / u) * x + κ * (2 * (s - 1))) =
      x * ((1 - κ) / u + κ / (u - x))
    have hD_pos : 0 < 2 * (1 + d) * s ^ 2 + (1 - d) * (s + 1) := by
      have : 1 ≤ s := Real.one_le_sqrt.2 ((one_le_div hux).2 (by linarith))
      nlinarith [sq_nonneg s, mul_nonneg (by positivity : 0 ≤ d)
        (show 0 ≤ (s - 1) * (2 * s + 1) by nlinarith)]
    rw [div_mul_eq_mul_div, div_eq_iff hD_pos.ne']
    set a := Real.sqrt u
    set b := Real.sqrt (u - x)
    have ha0 : 0 < a := Real.sqrt_pos.2 hu
    have hb0 : 0 < b := Real.sqrt_pos.2 hux
    have ha : u = a ^ 2 := (Real.sq_sqrt hu.le).symm
    have hux_eq : u - x = b ^ 2 := (Real.sq_sqrt hux.le).symm
    have hx_eq : x = a ^ 2 - b ^ 2 := by linarith
    have hs_eq : s = a / b := Real.sqrt_div hu.le _
    rw [hs_eq, hux_eq, ha, hx_eq]
    simp only [κ]
    field_simp [ha0.ne', hb0.ne']
    ring
  linear_combination hbase

/-- **Edgewise M/G/1 Pigou inequality**: for `0 ≤ x < u` and `y < u`,
`x * mg1Latency u σ x ≤ mg1Bound u σ x * (y * mg1Latency u σ y + (x - y) * mg1Latency u σ x)`. -/
theorem mg1_pigou_ineq {u σ x y : ℝ} (hx : 0 ≤ x) (hxu : x < u) (hyu : y < u) :
    x * mg1Latency u σ x ≤
      mg1Bound u σ x * (y * mg1Latency u σ y + (x - y) * mg1Latency u σ x) := by
  have hdiff := mg1_pigou_diff (σ := σ) hx hxu hyu
  have hux : 0 < u - x := sub_pos.2 hxu
  have huy : 0 < u - y := sub_pos.2 hyu
  have hb : 0 ≤ mg1Bound u σ x := zero_le_one.trans (one_le_mg1Bound hx hxu)
  linarith [show 0 ≤ mg1Bound u σ x * ((1 + σ ^ 2 * u ^ 2) / 2) *
      ((u - y - Real.sqrt (u * (u - x))) ^ 2 / ((u - y) * (u - x))) by positivity]

/-- **Attainment of the M/G/1 Pigou inequality**: at `y = u - √(u (u - x)) ∈ [0, x]`, the
edgewise inequality `mg1_pigou_ineq` holds with equality. -/
theorem mg1_pigou_eq {u σ x : ℝ} (hx : 0 ≤ x) (hxu : x < u) :
    let y := u - Real.sqrt (u * (u - x))
    0 ≤ y ∧ y ≤ x ∧
      x * mg1Latency u σ x =
        mg1Bound u σ x * (y * mg1Latency u σ y + (x - y) * mg1Latency u σ x) := by
  intro y
  have hu : 0 < u := lt_of_le_of_lt hx hxu
  have hux : 0 < u - x := sub_pos.2 hxu
  have hsqrt_le : Real.sqrt (u * (u - x)) ≤ u := Real.sqrt_le_iff.2 ⟨hu.le, by nlinarith⟩
  have hsqrt_ge : u - x ≤ Real.sqrt (u * (u - x)) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hyu : y < u := by
    have : 0 < Real.sqrt (u * (u - x)) := by positivity
    linarith
  have hdiff := mg1_pigou_diff (σ := σ) hx hxu hyu
  rw [show u - y - Real.sqrt (u * (u - x)) = 0 by simp only [y]; ring] at hdiff
  norm_num at hdiff
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Edgewise M/M/1 Pigou inequality**: for `0 ≤ x < u` and `y < u`,
`x * mm1Latency u x ≤ mm1Bound u x * (y * mm1Latency u y + (x - y) * mm1Latency u x)`. -/
theorem mm1_pigou_ineq {u x y : ℝ} (hx : 0 ≤ x) (hxu : x < u) (hyu : y < u) :
    x * mm1Latency u x ≤
      mm1Bound u x * (y * mm1Latency u y + (x - y) * mm1Latency u x) := by
  have hu : 0 < u := lt_of_le_of_lt hx hxu
  have h := mg1_pigou_ineq (σ := u⁻¹) hx hxu hyu
  rwa [mg1Latency_inv_eq_mm1Latency hu.ne' hxu.ne, mg1Latency_inv_eq_mm1Latency hu.ne' hyu.ne,
    mg1Bound_inv_eq_mm1Bound hu.ne'] at h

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
  rcases isEmpty_or_nonempty E with _ | ⟨⟨e₀⟩⟩
  · simp [G.cost_eq_sum_edgeFlow]
  have hα0 : 0 ≤ α := (hBpos e₀).le.trans (hBα e₀)
  have hvi := hf.cost_le_sum_mul_pathLatency hg
  simp only [pathLatency, G.sum_mul_sum_resources, G.cost_eq_sum_edgeFlow] at hvi ⊢
  have hsum : ∑ e : E, G.edgeFlow f e * G.latency e (G.edgeFlow f e) ≤
      ∑ e : E, α * (G.edgeFlow g e * G.latency e (G.edgeFlow g e) +
        (G.edgeFlow f e - G.edgeFlow g e) * G.latency e (G.edgeFlow f e)) := by
    refine Finset.sum_le_sum fun e _ => (hedge e).trans (mul_le_mul_of_nonneg_right (hBα e) ?_)
    have hfe0 : 0 ≤ G.edgeFlow f e := Finset.sum_nonneg fun p _ => hf.1.1 p
    nlinarith [hedge e, hBpos e, mul_nonneg hfe0 (hlat0 e)]
  rw [← Finset.mul_sum] at hsum
  simp only [sub_mul, add_sub_assoc', Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  nlinarith [mul_nonneg hα0 (sub_nonneg.2 hvi)]

/-- **M/G/1 price-of-anarchy upper bound (headroom form)** ([Roughgarden2003], Section 5.3):
if every edge `e` has M/G/1 latency `mg1Latency (u e) (σ e)`, `f` is a Wardrop
equilibrium with `G.edgeFlow f e ≤ R_max < u e`, `g` is a feasible flow with `G.edgeFlow g e < u e`,
and `mg1Bound (u e) (σ e) R_max ≤ α` on every edge, then `G.cost f ≤ α * G.cost g`. -/
theorem IsWardrop.cost_le_mg1Bound_mul [DecidableEq K] [Finite E]
    {u σ : E → ℝ} {R_max α : ℝ} (hRu : ∀ e, R_max < u e)
    (hlat : ∀ e, G.latency e = mg1Latency (u e) (σ e))
    (hα : ∀ e, mg1Bound (u e) (σ e) R_max ≤ α)
    {f g : P → ℝ} (hf : G.IsWardrop f) (hg : G.IsFeasible g)
    (hfR : ∀ e, G.edgeFlow f e ≤ R_max) (hgu : ∀ e, G.edgeFlow g e < u e) :
    G.cost f ≤ α * G.cost g := by
  have hfe0 : ∀ e, 0 ≤ G.edgeFlow f e := fun e => Finset.sum_nonneg fun p _ => hf.1.1 p
  have hfeu : ∀ e, G.edgeFlow f e < u e := fun e => lt_of_le_of_lt (hfR e) (hRu e)
  exact hf.cost_le_mul_of_edgeFlow_mul_le (fun e => mg1Bound (u e) (σ e) (G.edgeFlow f e)) hg
    (fun e => lt_of_lt_of_le zero_lt_one (one_le_mg1Bound (hfe0 e) (hfeu e)))
    (fun e => (mg1Bound_mono_right (hfe0 e) (hfR e) (hRu e)).trans (hα e))
    (fun e => by rw [hlat e]; exact (mg1Latency_pos (hfe0 e) (hfeu e)).le)
    (fun e => by rw [hlat e]; exact mg1_pigou_ineq (hfe0 e) (hfeu e) (hgu e))

/-- **M/G/1 price-of-anarchy upper bound under bounded total demand** ([Roughgarden2003],
Proposition 5.5, p. 21): if every edge `e` has M/G/1 latency `mg1Latency (u e) (σ e)` with
`R_max < u e`, the sum of all commodity rates is at most `R_max`, and
`mg1Bound (u e) (σ e) R_max ≤ α` on every edge, then every Wardrop equilibrium `f` costs at most
`α` times every feasible flow `g`. -/
theorem IsWardrop.cost_le_mg1Bound_mul_of_sum_rate_le [Fintype K] [DecidableEq K] [Finite E]
    {u σ : E → ℝ} {R_max α : ℝ} (hRu : ∀ e, R_max < u e)
    (hlat : ∀ e, G.latency e = mg1Latency (u e) (σ e))
    (hα : ∀ e, mg1Bound (u e) (σ e) R_max ≤ α)
    (hrate : ∑ k : K, G.rate k ≤ R_max)
    {f g : P → ℝ} (hf : G.IsWardrop f) (hg : G.IsFeasible g) :
    G.cost f ≤ α * G.cost g :=
  hf.cost_le_mg1Bound_mul hRu hlat hα hg
    (fun e => (hf.1.edgeFlow_le_sum_rate e).trans hrate)
    (fun e => lt_of_le_of_lt ((hg.edgeFlow_le_sum_rate e).trans hrate) (hRu e))

/-- **M/M/1 price-of-anarchy upper bound (headroom form)** ([Roughgarden2003], Section 5.2):
if every edge `e` has M/M/1 latency `mm1Latency (u e)` with `u_min ≤ u e`, `R_max < u_min`,
`f` is a Wardrop equilibrium with `G.edgeFlow f e ≤ R_max`, and `g` is a feasible flow with
`G.edgeFlow g e < u e`, then `G.cost f ≤ mm1Bound u_min R_max * G.cost g`. -/
theorem IsWardrop.cost_le_mm1Bound_mul [DecidableEq K] [Finite E]
    {u : E → ℝ} {u_min R_max : ℝ} (hRu : R_max < u_min)
    (hu : ∀ e, u_min ≤ u e) (hlat : ∀ e, G.latency e = mm1Latency (u e))
    {f g : P → ℝ} (hf : G.IsWardrop f) (hg : G.IsFeasible g)
    (hfR : ∀ e, G.edgeFlow f e ≤ R_max) (hgu : ∀ e, G.edgeFlow g e < u e) :
    G.cost f ≤ mm1Bound u_min R_max * G.cost g := by
  have hfe0 : ∀ e, 0 ≤ G.edgeFlow f e := fun e => Finset.sum_nonneg fun p _ => hf.1.1 p
  have hRue : ∀ e, R_max < u e := fun e => lt_of_lt_of_le hRu (hu e)
  have hfeu : ∀ e, G.edgeFlow f e < u e := fun e => lt_of_le_of_lt (hfR e) (hRue e)
  exact hf.cost_le_mul_of_edgeFlow_mul_le (fun e => mm1Bound (u e) (G.edgeFlow f e)) hg
    (fun e => lt_of_lt_of_le zero_lt_one (one_le_mm1Bound (hfe0 e) (hfeu e)))
    (fun e =>
      have hR : 0 ≤ R_max := (hfe0 e).trans (hfR e)
      (mm1Bound_mono_right (lt_of_le_of_lt hR (hRue e)) (hfR e) (hRue e)).trans
        (mm1Bound_anti_left hR hRu (hu e)))
    (fun e => by rw [hlat e]; exact (mm1Latency_pos (hfeu e)).le)
    (fun e => by rw [hlat e]; exact mm1_pigou_ineq (hfe0 e) (hfeu e) (hgu e))

/-- **M/M/1 price-of-anarchy upper bound** ([Roughgarden2003], Proposition 5.3, p. 20):
if every edge has M/M/1 latency `mm1Latency (u e)` with `u_min ≤ u e` and the sum of all
commodity demand rates is at most `R_max < u_min`, then every Wardrop equilibrium `f`
costs at most `(1 + √(u_min / (u_min - R_max))) / 2` times every feasible flow `g`. -/
theorem IsWardrop.cost_le_mm1Bound_mul_of_sum_rate_le [Fintype K] [DecidableEq K] [Finite E]
    {u : E → ℝ} {u_min R_max : ℝ} (hRu : R_max < u_min)
    (hu : ∀ e, u_min ≤ u e) (hlat : ∀ e, G.latency e = mm1Latency (u e))
    (hrate : ∑ k : K, G.rate k ≤ R_max)
    {f g : P → ℝ} (hf : G.IsWardrop f) (hg : G.IsFeasible g) :
    G.cost f ≤ mm1Bound u_min R_max * G.cost g :=
  hf.cost_le_mm1Bound_mul hRu hu hlat hg
    (fun e => (hf.1.edgeFlow_le_sum_rate e).trans hrate)
    (fun e => lt_of_le_of_lt ((hg.edgeFlow_le_sum_rate e).trans hrate) (lt_of_lt_of_le hRu (hu e)))

end UpperBounds

/-! ### Union-of-paths networks and exact tightness without constant functions -/

section Tightness

/-- Right upper semicontinuity of `mg1Latency u σ` at `0`. -/
private theorem mg1Latency_right_cont_zero {u σ : ℝ} (hu : 0 < u) :
    ∀ ε > 0, ∃ δ > 0, ∀ z, 0 ≤ z → z < δ → mg1Latency u σ z < mg1Latency u σ 0 + ε := by
  have hcont : ContinuousAt (mg1Latency u σ) 0 := by
    unfold mg1Latency
    fun_prop (disch := simp [hu.ne'])
  intro ε hε
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.1 hcont ε hε
  refine ⟨δ, hδ, fun z hz hzd => ?_⟩
  have h1 := hdist (x := z) (by simpa [Real.dist_eq, abs_of_nonneg hz] using hzd)
  rw [Real.dist_eq, abs_lt] at h1
  linarith

/-- **Union-of-paths tightness for M/G/1 queueing latencies** ([Roughgarden2003], Proposition 5.5,
p. 21): for `0 < R_max < u`, `σ : ℝ`, and every `β < mg1Bound u σ R_max`, there exists a
single-commodity union-of-paths network of rate `R_max` whose every edge has latency
`mg1Latency u σ`, a Wardrop equilibrium `f`, and a feasible flow `g` with `0 < G.cost g` and
`β * G.cost g < G.cost f`. -/
theorem exists_mg1_lt_cost {u σ R_max β : ℝ} (hR : 0 < R_max) (hRu : R_max < u)
    (hβ : β < mg1Bound u σ R_max) :
    ∃ (q n p : ℕ) (f g : Fin (n + 1) → ℝ),
      (unionOfPaths q n p (mg1Latency u σ) (mg1Latency u σ) R_max).IsWardrop f ∧
      (unionOfPaths q n p (mg1Latency u σ) (mg1Latency u σ) R_max).IsFeasible g ∧
      0 < (unionOfPaths q n p (mg1Latency u σ) (mg1Latency u σ) R_max).cost g ∧
      β * (unionOfPaths q n p (mg1Latency u σ) (mg1Latency u σ) R_max).cost g <
        (unionOfPaths q n p (mg1Latency u σ) (mg1Latency u σ) R_max).cost f := by
  have hu : 0 < u := lt_trans hR hRu
  obtain ⟨hy0, -, heq⟩ := mg1_pigou_eq (σ := σ) hR.le hRu
  set y := u - Real.sqrt (u * (u - R_max))
  have hy_lt : y < R_max := by
    have h2 : u - R_max < Real.sqrt (u * (u - R_max)) :=
      Real.lt_sqrt_of_sq_lt (by nlinarith)
    simp only [y]
    linarith
  have hℓ0 : 0 < mg1Latency u σ 0 := mg1Latency_pos le_rfl hu
  have hℓy : 0 < mg1Latency u σ y := mg1Latency_pos hy0 (lt_trans hy_lt hRu)
  have hℓR : 0 < mg1Latency u σ R_max := mg1Latency_pos hR.le hRu
  have hry : 0 < R_max - y := sub_pos.2 hy_lt
  have hD_pos : 0 < y * mg1Latency u σ y + (R_max - y) * mg1Latency u σ R_max := by positivity
  have hratio : mg1Bound u σ R_max =
      R_max * mg1Latency u σ R_max /
        (y * mg1Latency u σ y + (R_max - y) * mg1Latency u σ R_max) :=
    (eq_div_iff hD_pos.ne').2 heq.symm
  exact exists_unionOfPaths_lt_cost hR hy0 hy_lt hℓR hℓy.le hℓ0
    (fun z hz hzr => mg1Latency_pos hz (lt_of_le_of_lt hzr hRu))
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
  refine ⟨fun hβ K P E _ _ _ _ _ G u σ f g hmem hlat hrate hf hg =>
    hf.cost_le_mg1Bound_mul_of_sum_rate_le
      (fun e => lt_of_lt_of_le hRu (hL _ (hmem e))) hlat (fun e => hβ _ (hmem e)) hrate hg,
    fun hall p hp => by_contra fun hlt => ?_⟩
  obtain ⟨q, n, p', f, g, hw, hg, -, hgt⟩ :=
    exists_mg1_lt_cost (σ := p.2) hR (lt_of_lt_of_le hRu (hL p hp)) (not_le.1 hlt)
  have hbound := hall Unit (Fin (n + 1)) (Fin q ⊕ Fin n × Fin p')
    (unionOfPaths q n p' (mg1Latency p.1 p.2) (mg1Latency p.1 p.2) R_max)
    (fun _ => p.1) (fun _ => p.2) f g
    (fun _ => hp) (fun e => by cases e <;> rfl) (by simp [unionOfPaths]) hw hg
  linarith

/-- **Union-of-paths tightness for M/M/1 queueing latencies** ([Roughgarden2003], Proposition 5.3,
p. 20): for `0 < R_max < u_min` and every `β < mm1Bound u_min R_max`, there exists a
single-commodity union-of-paths network of rate `R_max` whose every edge has latency
`mm1Latency u_min`, a Wardrop equilibrium `f`, and a feasible flow `g` with `0 < G.cost g` and
`β * G.cost g < G.cost f`. -/
theorem exists_mm1_lt_cost {u_min R_max β : ℝ} (hR : 0 < R_max) (hRu : R_max < u_min)
    (hβ : β < mm1Bound u_min R_max) :
    ∃ (q n p : ℕ) (f g : Fin (n + 1) → ℝ),
      (unionOfPaths q n p (mm1Latency u_min) (mm1Latency u_min) R_max).IsWardrop f ∧
      (unionOfPaths q n p (mm1Latency u_min) (mm1Latency u_min) R_max).IsFeasible g ∧
      0 < (unionOfPaths q n p (mm1Latency u_min) (mm1Latency u_min) R_max).cost g ∧
      β * (unionOfPaths q n p (mm1Latency u_min) (mm1Latency u_min) R_max).cost g <
        (unionOfPaths q n p (mm1Latency u_min) (mm1Latency u_min) R_max).cost f := by
  have hu : 0 < u_min := lt_trans hR hRu
  obtain ⟨q, n, p, f, g, hw, hg, hcg, hgt⟩ :=
    exists_mg1_lt_cost hR hRu (by rwa [mg1Bound_inv_eq_mm1Bound hu.ne'])
  let G₁ := unionOfPaths q n p (mg1Latency u_min u_min⁻¹) (mg1Latency u_min u_min⁻¹) R_max
  let G₂ := unionOfPaths q n p (mm1Latency u_min) (mm1Latency u_min) R_max
  have hlat_eq {h : Fin (n + 1) → ℝ} (hh : G₁.IsFeasible h) (x : Fin (n + 1)) :
      G₁.pathLatency h x = G₂.pathLatency h x := by
    have hlt_u (z : Fin (n + 1)) : h z < u_min := by
      have hsum : ∑ y : Fin (n + 1), h y = R_max := by simpa [G₁, unionOfPaths] using hh.2 ()
      exact lt_of_le_of_lt (hsum ▸ Finset.single_le_sum (fun y _ => hh.1 y) (Finset.mem_univ z)) hRu
    obtain ⟨hl10, hl1S⟩ := unionOfPaths_pathLatency q n p _ _ R_max h
    obtain ⟨hl20, hl2S⟩ := unionOfPaths_pathLatency q n p _ _ R_max h
    refine Fin.cases ?_ (fun k => ?_) x
    · rw [hl10, hl20, mg1Latency_inv_eq_mm1Latency hu.ne' (hlt_u 0).ne]
    · rw [hl1S k, hl2S k, mg1Latency_inv_eq_mm1Latency hu.ne' (hlt_u k.succ).ne]
  have hcost_eq {h : Fin (n + 1) → ℝ} (hh : G₁.IsFeasible h) : G₁.cost h = G₂.cost h :=
    Finset.sum_congr rfl fun x _ => by rw [hlat_eq hh x]
  exact ⟨q, n, p, f, g,
    ⟨hw.1, fun x y hxy hpos => by rw [← hlat_eq hw.1 x, ← hlat_eq hw.1 y]; exact hw.2 x y hxy hpos⟩,
    hg, hcost_eq hg ▸ hcg, hcost_eq hg ▸ hcost_eq hw.1 ▸ hgt⟩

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
  refine ⟨fun hβ K P E _ _ _ _ _ G u f g hu hlat hrate hf hg => ?_,
    fun hall => by_contra fun hlt => ?_⟩
  · have := Fintype.ofFinite E
    refine (hf.cost_le_mm1Bound_mul_of_sum_rate_le hRu hu hlat hrate hg).trans ?_
    gcongr
    rw [G.cost_eq_sum_edgeFlow]
    exact Finset.sum_nonneg fun e _ => mul_nonneg (Finset.sum_nonneg fun p _ => hg.1 p)
      (by rw [hlat e]; exact (mm1Latency_pos (lt_of_le_of_lt
        ((hg.edgeFlow_le_sum_rate e).trans hrate) (lt_of_lt_of_le hRu (hu e)))).le)
  · obtain ⟨q, n, p, f, g, hw, hg, -, hgt⟩ := exists_mm1_lt_cost hR hRu (not_le.1 hlt)
    have hbound := hall Unit (Fin (n + 1)) (Fin q ⊕ Fin n × Fin p)
      (unionOfPaths q n p (mm1Latency u_min) (mm1Latency u_min) R_max) (fun _ => u_min) f g
      (fun _ => le_rfl) (fun e => by cases e <;> rfl) (by simp [unionOfPaths]) hw hg
    linarith

end Tightness

end NonatomicCongestionGame

end Cslib.GameTheory
