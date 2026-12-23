/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Congestion.BeckmannPotential
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of regret-minimizing flows to approximate Wardrop equilibria

In online routing ([BlumMansour2007AGT], Section 4.7, following Blum, Even-Dar and Ligett, 2006),
a population of nonatomic users routes traffic over `T` days, producing feasible daily flows
`f 0, …, f (T - 1)`. Following [BlumMansour2007AGT], Section 4.7, p. 97:

* A feasible flow `f` is **`ε`-Wardrop** (`IsApproxWardrop`, "`ε`-Nash" in [BlumMansour2007AGT],
  p. 97) if the excess total travel cost of `f` over rerouting along any feasible flow `g` (at the
  latencies induced by `f`) is at most `ε`:
  `G.cost f ≤ ∑ p, g p * G.pathLatency f p + ε`.
  At `ε = 0` this coincides with `G.IsWardrop f` (`isApproxWardrop_zero_iff`), and in the
  single-commodity unit-rate model (`K = Unit`, `rate () = 1`) it is equivalent to
  `∀ p, G.cost f ≤ G.pathLatency f p + ε`, i.e., `C(f) ≤ ε + min_p pathLatency f p` verbatim
  (`isApproxWardrop_unit_iff`).
* A sequence of daily flows `f 0, …, f (T - 1)` has **average external regret at most `ε`**
  (`HasAvgRegretLe`) if for every fixed feasible flow `g`,
  `(∑ t < T, G.cost (f t)) / T ≤ (∑ t < T, ∑ p, g p * G.pathLatency (f t) p) / T + ε`,
  which in the single-commodity unit-rate model equals the source's `R(T) ≤ ε * T` against every
  fixed path (`hasAvgRegretLe_unit_iff`).

This module formalizes [BlumMansour2007AGT], Section 4.7, pp. 96–98 (Theorem 4.18 and the
per-day `(1 - δ)`-fraction convergence theorem of Blum, Even-Dar and Ligett, 2006), together with
nonlinear time-average extensions:

* **Theorem 4.18 for affine latencies**
  (`HasAffineLatencies.isApproxWardrop_timeAverageFlow`,
  `HasAffineLatencies.isApproxWardrop_timeAverageFlow_unit`, [BlumMansour2007AGT], Theorem 4.18,
  p. 97): when every edge latency is nonnegative affine, average external regret `≤ ε` implies
  that `timeAverageFlow f T` is feasible and `ε`-Wardrop with *no* degradation in `ε`.
* **Cost Jensen bound** (`cost_timeAverageFlow_le`): whenever `x ↦ x * latency e x` is convex on
  `[0, ∞)`, `G.cost (timeAverageFlow f T) ≤ (∑ t < T, G.cost (f t)) / T`.
* **Original concave-latency generalization** (`isApproxWardrop_timeAverageFlow_of_concaveOn`,
  original): extends Theorem 4.18's Jensen proof to any concave latencies on `[0, ∞)` with convex
  edge cost `x ↦ x * latency e x`.
* **Original quadratic counterexample to literal `ε`-preservation**
  (`exists_not_isApproxWardrop_timeAverageFlow_sq`, original):
  for the convex quadratic latency `x ^ 2` on `pigouNetwork (· ^ 2) 1`, two daily flows have
  average regret `44 / 64` while their time average has Wardrop gap `45 / 64 > 44 / 64`, showing
  that literal `ε`-preservation requires concavity/linearity of `latency e` on the benchmark side.
* **Bounded-slope time-average and per-day convergence**
  (`isApproxWardrop_timeAverageFlow_of_lipschitz`,
  `isApproxWardrop_timeAverageFlow_of_convexOn_of_lipschitz`,
  `isWardrop_timeAverageFlow_of_hasAvgRegretLe_zero`,
  `isWardrop_of_hasAvgRegretLe_zero`,
  `card_isApproxWardrop_ge_of_lipschitz`,
  `sum_within_excessLatency_ge_of_isApproxWardrop_unit`,
  `card_daily_user_approx_wardrop_ge_of_lipschitz`, [BlumMansour2007AGT], Section 4.7, pp. 97–98):
  for *any* nondecreasing `L`-Lipschitz latencies on `[0, ∞)`, bounding edge-latency fluctuations
  via `(c_e(x_t) - c_e(x̂))^2 ≤ L * (x_t - x̂) * (c_e(x_t) - c_e(x̂))` proves that:
  1. `timeAverageFlow f T` is `(ε + 2 * totalFlow * √(|E| * L * ε))`-Wardrop (improving to
     `ε + totalFlow * √(|E| * L * ε)` when `latency e` is also convex on `[0, ∞)`), and at
     `ε = 0` every daily flow `f t` (`t < T`) as well as `timeAverageFlow f T` is an exact Wardrop
     equilibrium;
  2. for every `η > 0`, at least a `1 - (ε + 4 * totalFlow * √(|E| * L * ε)) / η` fraction of
     days `t < T` have `f t` `η`-Wardrop (`card_isApproxWardrop_ge_of_lipschitz`);
  3. in a single-commodity unit-rate network, on any `η`-Wardrop day at least a `1 - η / β`
     fraction of users experience latency within `β` of the best path
     (`sum_within_excessLatency_ge_of_isApproxWardrop_unit`), so for every `δ > 0` with
     `ε + 4 * √(|E| * L * ε) ≤ δ ^ 3`, at least a `1 - δ` fraction of days have at least a `1 - δ`
     fraction of users within `δ` of the day's best path
     (`card_daily_user_approx_wardrop_ge_of_lipschitz`).

## Main definitions

* `Cslib.GameTheory.NonatomicCongestionGame.IsApproxWardrop`: `ε`-approximate Wardrop equilibrium.
* `Cslib.GameTheory.NonatomicCongestionGame.HasAvgRegretLe`: time-averaged external path regret at
  most `ε` over `T` steps.
* `Cslib.GameTheory.NonatomicCongestionGame.approxBestPaths`: paths whose latency under `f` is
  within `β` of every path.
* `Cslib.GameTheory.timeAverageFlow`: the time-averaged path flow `(∑ t < T, f t p) / T`.

## Main results

* `Cslib.GameTheory.NonatomicCongestionGame.isApproxWardrop_unit_iff` and
  `Cslib.GameTheory.NonatomicCongestionGame.hasAvgRegretLe_unit_iff`: single-commodity unit-rate
  equivalences matching `C(f) ≤ ε + min_p pathLatency f p` and `R(T) ≤ ε * T`.
* `Cslib.GameTheory.NonatomicCongestionGame.cost_timeAverageFlow_le`: Jensen bound on
  `cost (timeAverageFlow f T)`.
* `Cslib.GameTheory.NonatomicCongestionGame.HasAffineLatencies.isApproxWardrop_timeAverageFlow` and
  `Cslib.GameTheory.NonatomicCongestionGame.HasAffineLatencies.isApproxWardrop_timeAverageFlow_unit`
  ([BlumMansour2007AGT], Theorem 4.18, p. 97): exact `ε`-Wardrop convergence for nonnegative
  affine latencies.
* `Cslib.GameTheory.NonatomicCongestionGame.isApproxWardrop_timeAverageFlow_of_concaveOn`
  (original): exact `ε`-Wardrop convergence for concave latencies with convex edge cost.
* `Cslib.GameTheory.NonatomicCongestionGame.exists_not_isApproxWardrop_timeAverageFlow_sq`
  (original): quadratic counterexample showing literal `ε` fails without concavity/linearity of
  `latency e`.
* `Cslib.GameTheory.NonatomicCongestionGame.isApproxWardrop_timeAverageFlow_of_lipschitz`,
  `Cslib.GameTheory.NonatomicCongestionGame.isWardrop_timeAverageFlow_of_hasAvgRegretLe_zero`,
  `Cslib.GameTheory.NonatomicCongestionGame.isWardrop_of_hasAvgRegretLe_zero`,
  `Cslib.GameTheory.NonatomicCongestionGame.card_isApproxWardrop_ge_of_lipschitz`,
  `Cslib.GameTheory.NonatomicCongestionGame.sum_within_excessLatency_ge_of_isApproxWardrop_unit`,
  and `Cslib.GameTheory.NonatomicCongestionGame.card_daily_user_approx_wardrop_ge_of_lipschitz`
  (plus `isApproxWardrop_timeAverageFlow_of_convexOn_of_lipschitz`; [BlumMansour2007AGT],
  Section 4.7, pp. 97–98): time-average and per-day `(1 - δ)`-fraction convergence for general
  nonlinear nondecreasing bounded-slope latencies.

## References

* [BlumMansour2007AGT]
* [Roughgarden2007Routing]
-/

public section

namespace Cslib.GameTheory

open Finset

/-- The **time-averaged path flow** `(1 / T) ∑ t < T, f t` over `T` steps
([BlumMansour2007AGT], Section 4.7, Theorem 4.18). -/
@[expose] noncomputable def timeAverageFlow {P : Type*} (f : ℕ → P → ℝ) (T : ℕ) (p : P) : ℝ :=
  (∑ t ∈ range T, f t p) / T

/-- If `c : ℝ → ℝ` is nondecreasing and convex on `[0, ∞)`, then `x ↦ x * c x` is convex on
`[0, ∞)`. -/
private theorem convexOn_mul_of_monotoneOn_convexOn {c : ℝ → ℝ} (hm : MonotoneOn c (Set.Ici 0))
    (hc : ConvexOn ℝ (Set.Ici 0) c) : ConvexOn ℝ (Set.Ici 0) (fun x => x * c x) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hstep1 : (a * x + b * y) * c (a * x + b * y) ≤ (a * x + b * y) * (a * c x + b * c y) :=
    mul_le_mul_of_nonneg_left (hc.2 hx hy ha hb hab)
      (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))
  have hcheb : 0 ≤ (x - y) * (c x - c y) := by
    rcases le_total y x with h | h
    · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (hm hy hx h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (sub_nonpos.2 (hm hx hy h))
  have hident : a * (x * c x) + b * (y * c y) - (a * x + b * y) * (a * c x + b * c y) =
      a * b * ((x - y) * (c x - c y)) := by
    linear_combination -(a * (x * c x) + b * (y * c y)) * hab
  nlinarith [mul_nonneg ha hb]

namespace NonatomicCongestionGame

section Definitions

variable {K P E : Type*} [Fintype P] [DecidableEq E] (G : NonatomicCongestionGame K P E)

/-- An **`ε`-approximate Wardrop equilibrium** ("`ε`-Nash flow" in [BlumMansour2007AGT],
Section 4.7, p. 97): a feasible flow `f` whose cost exceeds the latency under `f` of any feasible
rerouting `g` by at most `ε`. -/
@[expose] def IsApproxWardrop [DecidableEq K] (ε : ℝ) (f : P → ℝ) : Prop :=
  G.IsFeasible f ∧ ∀ g, G.IsFeasible g → G.cost f ≤ ∑ p, g p * G.pathLatency f p + ε

/-- A sequence of flows `f 0, …, f (T - 1)` has **average external regret at most `ε`**
([BlumMansour2007AGT], Section 4.7, p. 97) over a positive horizon `T > 0` if each `f t` (`t < T`)
is feasible and the average flow cost exceeds that of any fixed feasible benchmark flow `g` by at
most `ε`. Requiring `0 < T` avoids vacuous acceptance via `0 / 0 = 0` at `T = 0`. -/
@[expose] def HasAvgRegretLe [DecidableEq K] (f : ℕ → P → ℝ) (T : ℕ) (ε : ℝ) : Prop :=
  0 < T ∧ (∀ t < T, G.IsFeasible (f t)) ∧ ∀ g, G.IsFeasible g →
    (∑ t ∈ range T, G.cost (f t)) / T ≤
      (∑ t ∈ range T, ∑ p, g p * G.pathLatency (f t) p) / T + ε

/-- No flow sequence satisfies `HasAvgRegretLe` over horizon `T = 0`. -/
@[simp] theorem not_hasAvgRegretLe_zero [DecidableEq K] (f : ℕ → P → ℝ) (ε : ℝ) :
    ¬ G.HasAvgRegretLe f 0 ε :=
  fun h => Nat.not_lt_zero 0 h.1

/-- At `ε = 0`, `IsApproxWardrop 0 f` is equivalent to `IsWardrop f`. -/
theorem isApproxWardrop_zero_iff [DecidableEq K] {f : P → ℝ} :
    G.IsApproxWardrop 0 f ↔ G.IsWardrop f := by
  simp only [IsApproxWardrop, add_zero, isWardrop_iff_forall_cost_le_sum_mul_pathLatency]

/-- Monotonicity of `IsApproxWardrop` in the slack `ε`. -/
theorem IsApproxWardrop.mono [DecidableEq K] {G : NonatomicCongestionGame K P E}
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {f : P → ℝ} (hf : G.IsApproxWardrop ε₁ f) :
    G.IsApproxWardrop ε₂ f :=
  ⟨hf.1, fun g hg => (hf.2 g hg).trans (by linarith)⟩

omit [DecidableEq E] in
/-- For a single-commodity unit-rate network (`rate () = 1`), placing all unit flow on path `p` is
feasible, and any feasible flow yields a nonempty path set. -/
private theorem isFeasible_unitSinglePath {G : NonatomicCongestionGame Unit P E}
    (hr : G.rate () = 1) [DecidableEq P] (p : P) :
    G.IsFeasible (fun q => if q = p then 1 else 0) := by
  refine ⟨fun q => by dsimp only; split_ifs <;> norm_num, fun x => ?_⟩
  simp only [filter_true, sum_ite_eq', mem_univ, ↓reduceIte, Subsingleton.elim x (), hr]

omit [DecidableEq E] in
private theorem min_le_sum_mul_of_unitFeasible {G : NonatomicCongestionGame Unit P E}
    (hr : G.rate () = 1) {g : P → ℝ} (hg : G.IsFeasible g) (w : P → ℝ) :
    ∃ p₀ : P, w p₀ ≤ ∑ p, g p * w p := by
  have hsum_g : ∑ p, g p = 1 := by
    simpa only [eq_iff_true_of_subsingleton, filter_true, hr] using hg.2 ()
  have : Nonempty P := by
    by_contra h
    have : IsEmpty P := not_nonempty_iff.mp h
    simp at hsum_g
  obtain ⟨p₀, hp₀⟩ := Finite.exists_min w
  refine ⟨p₀, ?_⟩
  calc w p₀ = (∑ p, g p) * w p₀ := by rw [hsum_g, one_mul]
    _ = ∑ p, g p * w p₀ := sum_mul _ _ _
    _ ≤ ∑ p, g p * w p := sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hp₀ p) (hg.1 p)

/-- In a single-commodity unit-rate network (`K = Unit`, `G.rate () = 1`), `G.IsApproxWardrop ε f`
is equivalent to `G.IsFeasible f ∧ ∀ p, G.cost f ≤ G.pathLatency f p + ε`, matching
`C(f) ≤ ε + min_p pathLatency f p` in [BlumMansour2007AGT], Section 4.7, p. 97. -/
theorem isApproxWardrop_unit_iff {G : NonatomicCongestionGame Unit P E}
    (hr : G.rate () = 1) {ε : ℝ} {f : P → ℝ} :
    G.IsApproxWardrop ε f ↔ G.IsFeasible f ∧ ∀ p, G.cost f ≤ G.pathLatency f p + ε := by
  refine ⟨fun ⟨hf, hvi⟩ => ⟨hf, fun p => ?_⟩, fun ⟨hf, hmin⟩ => ⟨hf, fun g hg => ?_⟩⟩
  · classical
    have h := hvi (fun q => if q = p then 1 else 0) (isFeasible_unitSinglePath hr p)
    simpa only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte] using h
  · obtain ⟨p₀, hge⟩ := min_le_sum_mul_of_unitFeasible hr hg (G.pathLatency f)
    linarith [hmin p₀]

/-- In a single-commodity unit-rate network (`K = Unit`, `G.rate () = 1`), `G.HasAvgRegretLe f T ε`
is equivalent to `0 < T` and feasibility of each `f t` together with
`∀ p, (∑ t < T, G.cost (f t)) / T ≤ (∑ t < T, G.pathLatency (f t) p) / T + ε`, i.e.,
`R(T) ≤ ε * T` in [BlumMansour2007AGT], Section 4.7, p. 97. -/
theorem hasAvgRegretLe_unit_iff {G : NonatomicCongestionGame Unit P E}
    (hr : G.rate () = 1) {f : ℕ → P → ℝ} {T : ℕ} {ε : ℝ} :
    G.HasAvgRegretLe f T ε ↔
      0 < T ∧ (∀ t < T, G.IsFeasible (f t)) ∧
        ∀ p, (∑ t ∈ range T, G.cost (f t)) / T ≤
          (∑ t ∈ range T, G.pathLatency (f t) p) / T + ε := by
  refine ⟨fun ⟨hT, hf, hreg⟩ => ⟨hT, hf, fun p => ?_⟩,
    fun ⟨hT, hf, hmin⟩ => ⟨hT, hf, fun g hg => ?_⟩⟩
  · classical
    have h := hreg (fun q => if q = p then 1 else 0) (isFeasible_unitSinglePath hr p)
    simpa only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte] using h
  · have hswap : (∑ t ∈ range T, ∑ p, g p * G.pathLatency (f t) p) / T =
        ∑ p, g p * ((∑ t ∈ range T, G.pathLatency (f t) p) / T) := by
      rw [sum_comm, sum_div]
      refine sum_congr rfl fun p _ => by rw [← mul_sum, mul_div_assoc]
    rw [hswap]
    obtain ⟨p₀, hge⟩ := min_le_sum_mul_of_unitFeasible hr hg
      (fun p => (∑ t ∈ range T, G.pathLatency (f t) p) / T)
    linarith [hmin p₀]

omit [DecidableEq E] in
/-- The time average of feasible daily flows over `T > 0` days is feasible. -/
theorem isFeasible_timeAverageFlow [DecidableEq K] {f : ℕ → P → ℝ} {T : ℕ} (hT : 0 < T)
    (hf : ∀ t < T, G.IsFeasible (f t)) :
    G.IsFeasible (timeAverageFlow f T) := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  refine ⟨fun p => div_nonneg (sum_nonneg fun t ht => (hf t (mem_range.1 ht)).1 p) hT_pos.le,
    fun k => ?_⟩
  simp only [timeAverageFlow, ← sum_div]
  rw [sum_comm]
  have hsum : ∑ t ∈ range T, ∑ p with G.commodity p = k, f t p = T * G.rate k := by
    have hcongr : ∀ t ∈ range T, ∑ p with G.commodity p = k, f t p = G.rate k :=
      fun t ht => (hf t (mem_range.1 ht)).2 k
    rw [sum_congr rfl hcongr, sum_const, card_range, nsmul_eq_mul]
  rw [hsum, mul_div_cancel_left₀ _ hT_pos.ne']

/-- `edgeFlow` commutes with `timeAverageFlow`. -/
theorem edgeFlow_timeAverageFlow (f : ℕ → P → ℝ) (T : ℕ) (e : E) :
    G.edgeFlow (timeAverageFlow f T) e = (∑ t ∈ range T, G.edgeFlow (f t) e) / T := by
  simp only [edgeFlow, timeAverageFlow, ← sum_div]
  rw [sum_comm]

end Definitions

/-! ### Cost Jensen bound and Theorem 4.18 -/

section JensenAndAffine

variable {K P E : Type*} [Fintype P] [DecidableEq E] {G : NonatomicCongestionGame K P E}

/-- Time-averaged total cost written edge by edge. -/
private theorem avgCost_eq_sum_edgeFlow [Fintype E] {G : NonatomicCongestionGame K P E}
    (f : ℕ → P → ℝ) (T : ℕ) :
    (∑ t ∈ range T, G.cost (f t)) / T =
      ∑ e, (∑ t ∈ range T, G.edgeFlow (f t) e * G.latency e (G.edgeFlow (f t) e)) / T := by
  have hc : ∀ t ∈ range T, G.cost (f t) =
      ∑ e, G.edgeFlow (f t) e * G.latency e (G.edgeFlow (f t) e) :=
    fun t _ => G.cost_eq_sum_edgeFlow (f t)
  rw [sum_congr rfl hc, sum_comm, sum_div]

/-- Time-averaged benchmark cost against `g` written edge by edge. -/
private theorem avgPathLatency_eq_sum_edgeFlow [Fintype E] {G : NonatomicCongestionGame K P E}
    (f : ℕ → P → ℝ) (g : P → ℝ) (T : ℕ) :
    (∑ t ∈ range T, ∑ p, g p * G.pathLatency (f t) p) / T =
      ∑ e, G.edgeFlow g e * ((∑ t ∈ range T, G.latency e (G.edgeFlow (f t) e)) / T) := by
  have hex : ∀ t ∈ range T, ∑ p, g p * G.pathLatency (f t) p =
      ∑ e, G.edgeFlow g e * G.latency e (G.edgeFlow (f t) e) :=
    fun t _ => G.sum_mul_sum_resources g _
  rw [sum_congr rfl hex, sum_comm, sum_div]
  exact sum_congr rfl fun e _ => by rw [← mul_sum, mul_div_assoc]

/-- When `x ↦ x * latency e x` is convex on `[0, ∞)` for every resource `e` (in particular for
every nondecreasing convex latency), the cost of the time-averaged flow is at most the time average
of the daily flow costs. -/
theorem cost_timeAverageFlow_le [Finite E]
    (hconv : ∀ e, ConvexOn ℝ (Set.Ici 0) (fun x => x * G.latency e x))
    {f : ℕ → P → ℝ} {T : ℕ} (hT : 0 < T) (hf : ∀ t < T, ∀ p, 0 ≤ f t p) :
    G.cost (timeAverageFlow f T) ≤ (∑ t ∈ range T, G.cost (f t)) / T := by
  have := Fintype.ofFinite E
  rw [G.cost_eq_sum_edgeFlow, avgCost_eq_sum_edgeFlow]
  refine sum_le_sum fun e _ => ?_
  have hj := (hconv e).map_sum_le (fun _ _ => by positivity : ∀ _ ∈ range T, (0 : ℝ) ≤ (T : ℝ)⁻¹)
    (by simp [hT.ne']) (fun t ht => G.edgeFlow_nonneg (hf t (mem_range.1 ht)) e)
  simp only [smul_eq_mul, ← div_eq_inv_mul, ← sum_div] at hj
  rwa [G.edgeFlow_timeAverageFlow]

/-- **Original concave-latency generalization of [BlumMansour2007AGT], Theorem 4.18**: if
`latency e` is concave on `[0, ∞)` and `x ↦ x * latency e x` is convex on `[0, ∞)` (for instance,
`c(x) = a x + b` or `c(x) = x ^ α` with `0 ≤ α ≤ 1`), then any flow sequence with average external
regret at most `ε` over `T` steps has time-average flow that is feasible and `ε`-Wardrop. -/
theorem isApproxWardrop_timeAverageFlow_of_concaveOn [DecidableEq K] [Finite E]
    (hconc : ∀ e, ConcaveOn ℝ (Set.Ici 0) (G.latency e))
    (hconv : ∀ e, ConvexOn ℝ (Set.Ici 0) (fun x => x * G.latency e x))
    {f : ℕ → P → ℝ} {T : ℕ} {ε : ℝ}
    (hreg : G.HasAvgRegretLe f T ε) :
    G.IsApproxWardrop ε (timeAverageFlow f T) := by
  have := Fintype.ofFinite E
  have hT := hreg.1
  refine ⟨G.isFeasible_timeAverageFlow hT hreg.2.1, fun g hg => ?_⟩
  have hcost_le := cost_timeAverageFlow_le hconv hT fun t ht => (hreg.2.1 t ht).1
  have hreg_g := hreg.2.2 g hg
  have hlat_le : (∑ t ∈ range T, ∑ p, g p * G.pathLatency (f t) p) / T ≤
      ∑ p, g p * G.pathLatency (timeAverageFlow f T) p := by
    rw [avgPathLatency_eq_sum_edgeFlow]
    simp only [pathLatency]
    rw [G.sum_mul_sum_resources g]
    gcongr with e
    · exact G.edgeFlow_nonneg hg.1 e
    · have hj := (hconc e).le_map_sum
        (fun _ _ => by positivity : ∀ _ ∈ range T, (0 : ℝ) ≤ (T : ℝ)⁻¹)
        (by simp [hT.ne']) (fun t ht => G.edgeFlow_nonneg (hreg.2.1 t (mem_range.1 ht)).1 e)
      simp only [smul_eq_mul, ← div_eq_inv_mul, ← sum_div] at hj
      rwa [G.edgeFlow_timeAverageFlow]
  linarith

/-- **Time-averaged no-regret routing with affine latencies is `ε`-Wardrop**
([BlumMansour2007AGT], Theorem 4.18, p. 97): if `G` has nonnegative affine latencies and
`f 0, …, f (T - 1)` has average external regret at most `ε`, then `timeAverageFlow f T` is feasible
and `ε`-Wardrop. -/
theorem HasAffineLatencies.isApproxWardrop_timeAverageFlow [DecidableEq K] [Finite E]
    (hG : G.HasAffineLatencies) {f : ℕ → P → ℝ} {T : ℕ} {ε : ℝ}
    (hreg : G.HasAvgRegretLe f T ε) :
    G.IsApproxWardrop ε (timeAverageFlow f T) := by
  obtain ⟨a, b, ha, -, hl⟩ := hG
  refine isApproxWardrop_timeAverageFlow_of_concaveOn
    (fun e => ⟨convex_Ici 0, fun x _ y _ u v _ _ huv => by
      simp only [smul_eq_mul, hl]
      linear_combination (b e) * huv⟩)
    (fun e => convexOn_mul_of_monotoneOn_convexOn
      (fun x _ y _ hxy => by rw [hl, hl]; nlinarith [ha e])
      ⟨convex_Ici 0, fun x _ y _ u v _ _ huv => by
        simp only [smul_eq_mul, hl]
        linear_combination -(b e) * huv⟩)
    hreg

/-- Single-commodity unit-rate form of Theorem 4.18 ([BlumMansour2007AGT], Section 4.7, p. 97,
verbatim): if `G` has nonnegative affine latencies, `G.rate () = 1`, each `f t` (`t < T`) is
feasible, and `R(T) ≤ ε * T` against every path `p`, then `timeAverageFlow f T` satisfies
`G.cost (timeAverageFlow f T) ≤ G.pathLatency (timeAverageFlow f T) p + ε` for every path `p`. -/
theorem HasAffineLatencies.isApproxWardrop_timeAverageFlow_unit [Finite E]
    {G : NonatomicCongestionGame Unit P E} (hG : G.HasAffineLatencies) (hr : G.rate () = 1)
    {f : ℕ → P → ℝ} {T : ℕ} (hT : 0 < T) {ε : ℝ}
    (hf : ∀ t < T, G.IsFeasible (f t))
    (hR : ∀ p, ∑ t ∈ range T, G.cost (f t) - ∑ t ∈ range T, G.pathLatency (f t) p ≤ ε * T) :
    G.IsApproxWardrop ε (timeAverageFlow f T) := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  refine hG.isApproxWardrop_timeAverageFlow ((hasAvgRegretLe_unit_iff hr).2 ⟨hT, hf, fun p => ?_⟩)
  rw [div_le_iff₀ hT_pos, add_mul, div_mul_cancel₀ _ hT_pos.ne']
  linarith [hR p]

/-- **Original quadratic counterexample to literal `ε`-preservation without concavity/linearity**
(inspired by [BlumMansour2007AGT], Section 4.7, pp. 97–98): on `pigouNetwork (· ^ 2) 1`, the
two-day sequence `f 0 = ![0, 1]`, `f 1 = ![1 / 2, 1 / 2]` has average external regret `44 / 64`,
whereas `timeAverageFlow f 2 = ![1 / 4, 3 / 4]` has Wardrop gap `45 / 64 > 44 / 64` and is
therefore *not* `(44 / 64)`-Wardrop. -/
theorem exists_not_isApproxWardrop_timeAverageFlow_sq :
    ∃ (f : ℕ → Fin 2 → ℝ),
      (pigouNetwork (fun x : ℝ => x ^ 2) 1).HasAvgRegretLe f 2 (44 / 64) ∧
        ¬ (pigouNetwork (fun x : ℝ => x ^ 2) 1).IsApproxWardrop (44 / 64)
          (timeAverageFlow f 2) := by
  let G := pigouNetwork (fun x : ℝ => x ^ 2) 1
  let f : ℕ → Fin 2 → ℝ := fun t => if t = 0 then ![0, 1] else ![1 / 2, 1 / 2]
  refine ⟨f, (hasAvgRegretLe_unit_iff rfl).2 ⟨by omega, fun t ht => ?_, fun p => ?_⟩, fun h => ?_⟩
  · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;>
      exact ⟨fun p => by fin_cases p <;> norm_num [f],
        fun _ => by norm_num [pigouNetwork, Fin.sum_univ_two, f]⟩
  · simp only [sum_range_succ, sum_range_zero, zero_add, pigouNetwork_cost, pathLatency,
      pigouNetwork_edgeFlow, f, ↓reduceIte]
    fin_cases p <;> norm_num [pigouNetwork]
  · have h0 := ((isApproxWardrop_unit_iff rfl).1 h).2 0
    have havg : timeAverageFlow f 2 = ![1 / 4, 3 / 4] := by
      ext i
      simp only [timeAverageFlow, sum_range_succ, sum_range_zero, zero_add, f, ↓reduceIte]
      fin_cases i <;> norm_num
    rw [havg, pigouNetwork_cost] at h0
    simp only [pathLatency, pigouNetwork_edgeFlow] at h0
    simp only [pigouNetwork, Finset.sum_singleton, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    norm_num at h0

end JensenAndAffine

/-! ### Bounded-slope time-average and per-day convergence (Section 4.7, pp. 97–98) -/

section BoundedSlopeNonlinear

variable {K P E : Type*} [Fintype P] [DecidableEq E] {G : NonatomicCongestionGame K P E}

/-- Core squared latency-fluctuation bound via Chebyshev covariance: if every resource latency is
nondecreasing and `L`-Lipschitz on `[0, ∞)` (`L ≥ 0`) and `f` has average regret at most `ε` over
`T > 0` steps, then
`(∑ t < T, ∑ e, (latency e (edgeFlow (f t) e) - latency e (edgeFlow fbar e)) ^ 2) / T ≤ L * ε`. -/
private theorem avg_sum_sq_latency_sub_le [DecidableEq K] [Fintype E] {L : ℝ} (hL : 0 ≤ L)
    (hm : ∀ e, MonotoneOn (G.latency e) (Set.Ici 0))
    (hlip : ∀ e x y, 0 ≤ x → x ≤ y → G.latency e y - G.latency e x ≤ L * (y - x))
    {f : ℕ → P → ℝ} {T : ℕ} {ε : ℝ}
    (hreg : G.HasAvgRegretLe f T ε) :
    (∑ t ∈ range T, ∑ e,
        (G.latency e (G.edgeFlow (f t) e) -
          G.latency e (G.edgeFlow (timeAverageFlow f T) e)) ^ 2) / T ≤ L * ε := by
  have hT := hreg.1
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  set fbar := timeAverageFlow f T
  have hfbar : G.IsFeasible fbar := G.isFeasible_timeAverageFlow hT hreg.2.1
  have hpt (e : E) (t : ℕ) (ht : t ∈ range T) :
      (G.latency e (G.edgeFlow (f t) e) - G.latency e (G.edgeFlow fbar e)) ^ 2 ≤
      L * ((G.edgeFlow (f t) e - G.edgeFlow fbar e) *
        (G.latency e (G.edgeFlow (f t) e) - G.latency e (G.edgeFlow fbar e))) := by
    have hxhat0 := G.edgeFlow_nonneg hfbar.1 e
    have hxt0 := G.edgeFlow_nonneg (hreg.2.1 t (mem_range.1 ht)).1 e
    rcases le_total (G.edgeFlow fbar e) (G.edgeFlow (f t) e) with hle | hle
    · nlinarith [hm e hxhat0 hxt0 hle, hlip e _ _ hxhat0 hle]
    · nlinarith [hm e hxt0 hxhat0 hle, hlip e _ _ hxt0 hle]
  have hcov (e : E) : (∑ t ∈ range T, (G.edgeFlow (f t) e - G.edgeFlow fbar e) *
      (G.latency e (G.edgeFlow (f t) e) - G.latency e (G.edgeFlow fbar e))) / T =
      (∑ t ∈ range T, G.edgeFlow (f t) e * G.latency e (G.edgeFlow (f t) e)) / T -
        G.edgeFlow fbar e * ((∑ t ∈ range T, G.latency e (G.edgeFlow (f t) e)) / T) := by
    have hxsum : ∑ t ∈ range T, G.edgeFlow (f t) e = (T : ℝ) * G.edgeFlow fbar e := by
      rw [G.edgeFlow_timeAverageFlow, mul_div_cancel₀ _ hT_pos.ne']
    simp only [sub_mul, mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, card_range,
      nsmul_eq_mul, hxsum]
    field_simp [hT_pos.ne']
    ring
  have h1 : (∑ t ∈ range T, ∑ e,
      (G.latency e (G.edgeFlow (f t) e) - G.latency e (G.edgeFlow fbar e)) ^ 2) / T ≤
      L * ∑ e, ((∑ t ∈ range T, G.edgeFlow (f t) e * G.latency e (G.edgeFlow (f t) e)) / T -
        G.edgeFlow fbar e * ((∑ t ∈ range T, G.latency e (G.edgeFlow (f t) e)) / T)) := by
    rw [sum_comm, sum_div, mul_sum]
    refine sum_le_sum fun e _ => ?_
    rw [← hcov e, ← mul_div_assoc, mul_sum]
    gcongr with t ht
    exact hpt e t ht
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hL)
  rw [sum_sub_distrib, ← avgCost_eq_sum_edgeFlow, ← avgPathLatency_eq_sum_edgeFlow]
  linarith [hreg.2.2 fbar hfbar]

/-- Average daily `L¹` latency deviation from the time-averaged flow:
`(∑ t < T, ∑ e, |c_e(x_e(f t)) - c_e(x_e(fbar))|) / T ≤ √(|E| * L * ε)`. -/
private theorem avg_sum_abs_latency_sub_le [DecidableEq K] [Fintype E] {L : ℝ}
    (hm : ∀ e, MonotoneOn (G.latency e) (Set.Ici 0))
    (hlip : ∀ e x y, 0 ≤ x → x ≤ y → G.latency e y - G.latency e x ≤ L * (y - x))
    {f : ℕ → P → ℝ} {T : ℕ} {ε : ℝ}
    (hreg : G.HasAvgRegretLe f T ε) :
    (∑ t ∈ range T, ∑ e, |G.latency e (G.edgeFlow (f t) e) -
        G.latency e (G.edgeFlow (timeAverageFlow f T) e)|) / T ≤
      √((Fintype.card E : ℝ) * L * ε) := by
  rcases isEmpty_or_nonempty E with _ | ⟨⟨e₀⟩⟩
  · simp
  have hL : 0 ≤ L := by
    linarith [hm e₀ le_rfl zero_le_one zero_le_one, hlip e₀ 0 1 le_rfl zero_le_one]
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hreg.1
  have hcs := _root_.sq_sum_le_card_mul_sum_sq (s := range T ×ˢ (univ : Finset E))
    (f := fun p : ℕ × E => |G.latency p.2 (G.edgeFlow (f p.1) p.2) -
      G.latency p.2 (G.edgeFlow (timeAverageFlow f T) p.2)|)
  simp only [sum_product, card_product, card_range, card_univ, Nat.cast_mul, sq_abs] at hcs
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, div_le_iff₀ (by positivity)]
  have hsq := (div_le_iff₀ hT_pos).1 (avg_sum_sq_latency_sub_le hL hm hlip hreg)
  have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ T * Fintype.card E)
  nlinarith

omit [DecidableEq E] in
/-- All feasible flows of `G` have the same total path flow `∑ p, g p`. -/
private theorem sum_eq_of_isFeasible [DecidableEq K] {f g : P → ℝ}
    (hf : G.IsFeasible f) (hg : G.IsFeasible g) : ∑ p, g p = ∑ p, f p := by
  have hmaps : ∀ p ∈ (univ : Finset P), G.commodity p ∈ (univ : Finset P).image G.commodity :=
    fun p _ => mem_image_of_mem _ (mem_univ p)
  rw [← sum_fiberwise_of_maps_to hmaps, ← sum_fiberwise_of_maps_to hmaps]
  exact sum_congr rfl fun k _ => (hg.2 k).trans (hf.2 k).symm

/-- Bounding the path-latency inner product difference between day `t` and `timeAverageFlow f T`
for any feasible flow `h`. -/
private theorem abs_sum_mul_pathLatency_sub_le [DecidableEq K] [Fintype E]
    {f : ℕ → P → ℝ} {T : ℕ} (hT : 0 < T) (hf : ∀ t < T, G.IsFeasible (f t))
    {h : P → ℝ} (hh : G.IsFeasible h) (t : ℕ) :
    |(∑ p, h p * G.pathLatency (f t) p) -
        ∑ p, h p * G.pathLatency (timeAverageFlow f T) p| ≤
      (∑ p, f 0 p) * ∑ e, |G.latency e (G.edgeFlow (f t) e) -
        G.latency e (G.edgeFlow (timeAverageFlow f T) e)| := by
  have hedge_le (e : E) : G.edgeFlow h e ≤ ∑ p, f 0 p := by
    rw [← sum_eq_of_isFeasible (hf 0 hT) hh]
    exact sum_le_univ_sum_of_nonneg hh.1
  simp only [pathLatency]
  rw [G.sum_mul_sum_resources h, G.sum_mul_sum_resources h, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (G.edgeFlow_nonneg hh.1 e)]
  gcongr
  exact hedge_le e

/-- Weighted difference between the time-averaged path latencies and those at the time-average
flow, bounded in absolute value by `totalFlow * √(|E| * L * ε)`. -/
private theorem abs_avgPathLatency_sub_pathLatency_le [DecidableEq K] [Fintype E]
    {L : ℝ} (hm : ∀ e, MonotoneOn (G.latency e) (Set.Ici 0))
    (hlip : ∀ e x y, 0 ≤ x → x ≤ y → G.latency e y - G.latency e x ≤ L * (y - x))
    {f : ℕ → P → ℝ} {T : ℕ} {ε : ℝ} (hreg : G.HasAvgRegretLe f T ε)
    {g : P → ℝ} (hg : G.IsFeasible g) :
    |(∑ t ∈ range T, ∑ p, g p * G.pathLatency (f t) p) / T -
        ∑ p, g p * G.pathLatency (timeAverageFlow f T) p| ≤
      (∑ p, f 0 p) * √((Fintype.card E : ℝ) * L * ε) := by
  have hT := hreg.1
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have hf0 : 0 ≤ ∑ p, f 0 p := sum_nonneg fun p _ => (hreg.2.1 0 hT).1 p
  rw [show (∑ t ∈ range T, ∑ p, g p * G.pathLatency (f t) p) / T -
        ∑ p, g p * G.pathLatency (timeAverageFlow f T) p =
      (∑ t ∈ range T, ((∑ p, g p * G.pathLatency (f t) p) -
        ∑ p, g p * G.pathLatency (timeAverageFlow f T) p)) / T by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ _ hT_pos.ne']]
  rw [abs_div, abs_of_pos hT_pos]
  calc |∑ t ∈ range T, ((∑ p, g p * G.pathLatency (f t) p) -
          ∑ p, g p * G.pathLatency (timeAverageFlow f T) p)| / T
      ≤ (∑ t ∈ range T, (∑ p, f 0 p) * ∑ e, |G.latency e (G.edgeFlow (f t) e) -
          G.latency e (G.edgeFlow (timeAverageFlow f T) e)|) / T := by
        gcongr
        exact (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun t _ => abs_sum_mul_pathLatency_sub_le hT hreg.2.1 hg t)
    _ ≤ (∑ p, f 0 p) * √((Fintype.card E : ℝ) * L * ε) := by
        rw [← mul_sum, mul_div_assoc]
        gcongr
        exact avg_sum_abs_latency_sub_le hm hlip hreg

/-- **Bounded-slope time-average convergence to approximate Wardrop equilibrium**
([BlumMansour2007AGT], Section 4.7, pp. 97–98): if every resource latency is nondecreasing and
`L`-Lipschitz on `[0, ∞)`, then any flow sequence `f` with average external regret at
most `ε` over `T` steps has time-average flow `timeAverageFlow f T` that is
`(ε + 2 * (∑ p, f 0 p) * √(|E| * L * ε))`-Wardrop. -/
theorem isApproxWardrop_timeAverageFlow_of_lipschitz [DecidableEq K] [Fintype E] {L : ℝ}
    (hm : ∀ e, MonotoneOn (G.latency e) (Set.Ici 0))
    (hlip : ∀ e x y, 0 ≤ x → x ≤ y → G.latency e y - G.latency e x ≤ L * (y - x))
    {f : ℕ → P → ℝ} {T : ℕ} {ε : ℝ}
    (hreg : G.HasAvgRegretLe f T ε) :
    G.IsApproxWardrop (ε + 2 * (∑ p, f 0 p) * √((Fintype.card E : ℝ) * L * ε))
      (timeAverageFlow f T) := by
  have hT := hreg.1
  set fbar := timeAverageFlow f T
  have hfbar : G.IsFeasible fbar := G.isFeasible_timeAverageFlow hT hreg.2.1
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have hcov_nonneg : (∑ t ∈ range T, ∑ p, fbar p * G.pathLatency (f t) p) / T ≤
      (∑ t ∈ range T, G.cost (f t)) / T := by
    rw [avgPathLatency_eq_sum_edgeFlow, avgCost_eq_sum_edgeFlow]
    refine sum_le_sum fun e _ => ?_
    have hmv : MonovaryOn (fun t => G.edgeFlow (f t) e)
        (fun t => G.latency e (G.edgeFlow (f t) e)) (range T) := fun t ht s hs hlt =>
      le_of_not_gt fun hgt =>
        hlt.not_ge (hm e (G.edgeFlow_nonneg (hreg.2.1 s (mem_range.1 hs)).1 e)
          (G.edgeFlow_nonneg (hreg.2.1 t (mem_range.1 ht)).1 e) hgt.le)
    have hcheb := hmv.sum_mul_sum_le_card_mul_sum
    rw [card_range] at hcheb
    rw [G.edgeFlow_timeAverageFlow, div_mul_div_comm,
      div_le_div_iff₀ (by positivity) hT_pos]
    nlinarith
  have hfbar_diff := (abs_le.1 (abs_avgPathLatency_sub_pathLatency_le hm hlip hreg hfbar)).1
  refine ⟨hfbar, fun g hg => ?_⟩
  have hg_diff := (abs_le.1 (abs_avgPathLatency_sub_pathLatency_le hm hlip hreg hg)).2
  have hcost_fbar : ∑ p, fbar p * G.pathLatency fbar p = G.cost fbar := rfl
  linarith [hreg.2.2 g hg]

/-- **Original sharpened bounded-slope time-average bound for convex latencies** (inspired by
[BlumMansour2007AGT], Section 4.7, pp. 97–98): when resource latencies are convex, nondecreasing
and `L`-Lipschitz on `[0, ∞)`, convexity gives
`G.cost (timeAverageFlow f T) ≤ (∑ t < T, G.cost (f t)) / T` directly, eliminating one of the two
fluctuation error terms. -/
theorem isApproxWardrop_timeAverageFlow_of_convexOn_of_lipschitz [DecidableEq K] [Fintype E] {L : ℝ}
    (hm : ∀ e, MonotoneOn (G.latency e) (Set.Ici 0))
    (hconv : ∀ e, ConvexOn ℝ (Set.Ici 0) (G.latency e))
    (hlip : ∀ e x y, 0 ≤ x → x ≤ y → G.latency e y - G.latency e x ≤ L * (y - x))
    {f : ℕ → P → ℝ} {T : ℕ} {ε : ℝ}
    (hreg : G.HasAvgRegretLe f T ε) :
    G.IsApproxWardrop (ε + (∑ p, f 0 p) * √((Fintype.card E : ℝ) * L * ε))
      (timeAverageFlow f T) := by
  have hcost_le := cost_timeAverageFlow_le
    (fun e => convexOn_mul_of_monotoneOn_convexOn (hm e) (hconv e)) hreg.1
    fun t ht => (hreg.2.1 t ht).1
  refine ⟨G.isFeasible_timeAverageFlow hreg.1 hreg.2.1, fun g hg => ?_⟩
  have hg_diff := (abs_le.1 (abs_avgPathLatency_sub_pathLatency_le hm hlip hreg hg)).2
  linarith [hreg.2.2 g hg]

/-- **Zero-regret time-average convergence for bounded-slope latencies** (corollary of
`isApproxWardrop_timeAverageFlow_of_lipschitz`): at zero external regret (`ε = 0`), for any
nondecreasing `L`-Lipschitz latencies on `[0, ∞)`, the time-averaged flow is an exact Wardrop
equilibrium. -/
theorem isWardrop_timeAverageFlow_of_hasAvgRegretLe_zero [DecidableEq K] [Finite E] {L : ℝ}
    (hm : ∀ e, MonotoneOn (G.latency e) (Set.Ici 0))
    (hlip : ∀ e x y, 0 ≤ x → x ≤ y → G.latency e y - G.latency e x ≤ L * (y - x))
    {f : ℕ → P → ℝ} {T : ℕ}
    (hreg : G.HasAvgRegretLe f T 0) :
    G.IsWardrop (timeAverageFlow f T) := by
  have := Fintype.ofFinite E
  have h := isApproxWardrop_timeAverageFlow_of_lipschitz hm hlip hreg
  simp only [mul_zero, Real.sqrt_zero, add_zero] at h
  exact G.isApproxWardrop_zero_iff.1 h

/-! ### Per-day `(1 - δ)`-fraction convergence (Section 4.7, pp. 97–98) -/

/-- Per-day nonnegative Wardrop slack witness `Z t`: each daily flow `f t` (`t < T`) is
`(Z t)`-Wardrop with `0 ≤ Z t`, and the time average `(∑ t < T, Z t) / T` is at most
`ε + 4 * (∑ p, f 0 p) * √(|E| * L * ε)`. -/
private theorem exists_daily_wardrop_slack [DecidableEq K] [Fintype E] {L : ℝ}
    (hm : ∀ e, MonotoneOn (G.latency e) (Set.Ici 0))
    (hlip : ∀ e x y, 0 ≤ x → x ≤ y → G.latency e y - G.latency e x ≤ L * (y - x))
    {f : ℕ → P → ℝ} {T : ℕ} {ε : ℝ}
    (hreg : G.HasAvgRegretLe f T ε) :
    ∃ Z : ℕ → ℝ,
      (∀ t < T, 0 ≤ Z t) ∧
      (∀ t < T, G.IsApproxWardrop (Z t) (f t)) ∧
      (∑ t ∈ range T, Z t) / T ≤
        ε + 4 * (∑ p, f 0 p) * √((Fintype.card E : ℝ) * L * ε) := by
  have hT := hreg.1
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  set fbar := timeAverageFlow f T
  set M := ∑ p, f 0 p
  have hM0 : 0 ≤ M := sum_nonneg fun p _ => (hreg.2.1 0 hT).1 p
  set εbar := ε + 2 * M * √((Fintype.card E : ℝ) * L * ε)
  have hfbar_w : G.IsApproxWardrop εbar fbar :=
    isApproxWardrop_timeAverageFlow_of_lipschitz hm hlip hreg
  let Δ : ℕ → ℝ := fun t => ∑ e, |G.latency e (G.edgeFlow (f t) e) -
      G.latency e (G.edgeFlow fbar e)|
  let Z : ℕ → ℝ := fun t =>
    2 * M * Δ t + ((∑ p, f t p * G.pathLatency fbar p) - G.cost fbar + εbar)
  refine ⟨Z, fun t ht => ?_, fun t ht => ⟨hreg.2.1 t ht, fun g hg => ?_⟩, ?_⟩
  · have hΔ0 : 0 ≤ Δ t := sum_nonneg fun _ _ => abs_nonneg _
    have hy0 : 0 ≤ (∑ p, f t p * G.pathLatency fbar p) - G.cost fbar + εbar := by
      linarith [hfbar_w.2 (f t) (hreg.2.1 t ht)]
    dsimp only [Z]
    positivity
  · have hft_diff := (abs_le.1 (abs_sum_mul_pathLatency_sub_le hT hreg.2.1 (hreg.2.1 t ht) t)).2
    have hg_diff := (abs_le.1 (abs_sum_mul_pathLatency_sub_le hT hreg.2.1 hg t)).1
    have hcost_ft : ∑ p, f t p * G.pathLatency (f t) p = G.cost (f t) := rfl
    have hfbar_g := hfbar_w.2 g hg
    dsimp only [Z, Δ]
    linarith
  · have havg_f : (∑ t ∈ range T, ∑ p, f t p * G.pathLatency fbar p) / T = G.cost fbar := by
      rw [sum_comm, sum_div]
      exact sum_congr rfl fun p _ => by rw [← sum_mul, mul_div_right_comm]; rfl
    have hmul : 2 * M * ((∑ t ∈ range T, Δ t) / T) ≤
        2 * M * √((Fintype.card E : ℝ) * L * ε) := by
      gcongr
      exact avg_sum_abs_latency_sub_le hm hlip hreg
    dsimp only [Z]
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, add_div,
      sub_div, mul_div_cancel_left₀ _ hT_pos.ne', havg_f, ← mul_sum, mul_div_assoc]
    dsimp only [εbar]
    linarith

/-- **Zero-regret daily convergence for bounded-slope latencies**: at zero average external regret
(`ε = 0`), for any nondecreasing `L`-Lipschitz latencies on `[0, ∞)`, *every* daily flow `f t`
(`t < T`) is an exact Wardrop equilibrium. -/
theorem isWardrop_of_hasAvgRegretLe_zero [DecidableEq K] [Finite E] {L : ℝ} (_hL : 0 ≤ L)
    (hm : ∀ e, MonotoneOn (G.latency e) (Set.Ici 0))
    (hlip : ∀ e x y, 0 ≤ x → x ≤ y → G.latency e y - G.latency e x ≤ L * (y - x))
    {f : ℕ → P → ℝ} {T : ℕ} (hreg : G.HasAvgRegretLe f T 0)
    {t : ℕ} (ht : t < T) :
    G.IsWardrop (f t) := by
  have := Fintype.ofFinite E
  obtain ⟨Z, hZ0, hZw, hZavg⟩ := exists_daily_wardrop_slack hm hlip hreg
  simp only [mul_zero, Real.sqrt_zero, zero_add] at hZavg
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hreg.1
  have hZsum0 : ∑ s ∈ range T, Z s = 0 :=
    le_antisymm (by nlinarith [(div_le_iff₀ hT_pos).1 hZavg])
      (sum_nonneg fun s hs => hZ0 s (mem_range.1 hs))
  have hZt0 : Z t = 0 :=
    (sum_eq_zero_iff_of_nonneg fun s hs => hZ0 s (mem_range.1 hs)).1 hZsum0 t (mem_range.2 ht)
  exact G.isApproxWardrop_zero_iff.1 (hZt0 ▸ hZw t ht)

open Classical in
/-- **Per-day approximate Wardrop fraction bound** ([BlumMansour2007AGT], Section 4.7, pp. 97–98):
for nondecreasing `L`-Lipschitz latencies on `[0, ∞)`, average external regret at most
`ε` over `T` days, and any threshold `η > 0`, at least a
`1 - (ε + 4 * (∑ p, f 0 p) * √(|E| * L * ε)) / η` fraction of days `t < T` have `f t` `η`-Wardrop.
-/
theorem card_isApproxWardrop_ge_of_lipschitz [DecidableEq K] [Fintype E] {L : ℝ}
    (hm : ∀ e, MonotoneOn (G.latency e) (Set.Ici 0))
    (hlip : ∀ e x y, 0 ≤ x → x ≤ y → G.latency e y - G.latency e x ≤ L * (y - x))
    {f : ℕ → P → ℝ} {T : ℕ} {ε η : ℝ} (hη : 0 < η)
    (hreg : G.HasAvgRegretLe f T ε) :
    1 - (ε + 4 * (∑ p, f 0 p) * √((Fintype.card E : ℝ) * L * ε)) / η ≤
      (((range T).filter fun t => G.IsApproxWardrop η (f t)).card : ℝ) / T := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hreg.1
  obtain ⟨Z, hZ0, hZw, hZavg⟩ := exists_daily_wardrop_slack hm hlip hreg
  set bad := (range T).filter fun t => ¬ G.IsApproxWardrop η (f t)
  have hmarkov : η * (bad.card : ℝ) ≤ ∑ t ∈ range T, Z t := by
    calc η * (bad.card : ℝ) = ∑ _t ∈ bad, η := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ t ∈ bad, Z t := sum_le_sum fun t ht => by
          by_contra! hlt
          exact (mem_filter.1 ht).2 ((hZw t (mem_range.1 (mem_filter.1 ht).1)).mono hlt.le)
      _ ≤ ∑ t ∈ range T, Z t :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t ht _ => hZ0 t (mem_range.1 ht)
  have hbad_frac : (bad.card : ℝ) / T ≤
      (ε + 4 * (∑ p, f 0 p) * √((Fintype.card E : ℝ) * L * ε)) / η := by
    rw [div_le_div_iff₀ hT_pos hη]
    linarith [(div_le_iff₀ hT_pos).1 hZavg]
  have hpart : (((range T).filter fun t => G.IsApproxWardrop η (f t)).card : ℝ) + (bad.card : ℝ) =
      T := by
    simpa only [sum_const, card_range, nsmul_eq_mul, mul_one] using
      sum_filter_add_sum_filter_not (range T) (fun t => G.IsApproxWardrop η (f t))
        (fun _ => (1 : ℝ))
  have hsum_frac : (((range T).filter fun t => G.IsApproxWardrop η (f t)).card : ℝ) / T +
      (bad.card : ℝ) / T = 1 := by
    rw [← add_div, hpart, div_self hT_pos.ne']
  linarith

/-- The finite set of paths whose latency under `f` exceeds the latency of every path (in
particular, the best path) by at most `β`. -/
noncomputable def approxBestPaths (G : NonatomicCongestionGame K P E) (β : ℝ) (f : P → ℝ) :
    Finset P :=
  open Classical in
  univ.filter fun p => ∀ q, G.pathLatency f p ≤ G.pathLatency f q + β

@[simp] theorem mem_approxBestPaths {β : ℝ} {f : P → ℝ} {p : P} :
    p ∈ G.approxBestPaths β f ↔ ∀ q, G.pathLatency f p ≤ G.pathLatency f q + β := by
  classical
  simp only [approxBestPaths, mem_filter, mem_univ, true_and]

/-- **User-fraction latency bound on an `η`-Wardrop day** ([BlumMansour2007AGT], Section 4.7,
p. 97): in a single-commodity unit-rate network (`K = Unit`, `G.rate () = 1`), if `f` is `η`-Wardrop
and `β > 0`, then at least a `1 - η / β` fraction of users traverse a path in
`G.approxBestPaths β f`. -/
theorem sum_within_excessLatency_ge_of_isApproxWardrop_unit {G : NonatomicCongestionGame Unit P E}
    (hr : G.rate () = 1) {η β : ℝ} (hβ : 0 < β) {f : P → ℝ} (hf : G.IsApproxWardrop η f) :
    1 - η / β ≤ ∑ p ∈ G.approxBestPaths β f, f p := by
  classical
  have hsum1 : ∑ p, f p = 1 := by
    simpa only [eq_iff_true_of_subsingleton, filter_true, hr] using hf.1.2 ()
  obtain ⟨p₀, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum1.symm ▸ one_ne_zero)
  have : Nonempty P := ⟨p₀⟩
  obtain ⟨q₀, hq₀⟩ := Finite.exists_min (G.pathLatency f)
  set bad := univ \ G.approxBestPaths β f
  have hbad_sum : β * ∑ p ∈ bad, f p ≤ η := by
    calc β * ∑ p ∈ bad, f p = ∑ p ∈ bad, f p * β := by simp only [mul_sum, mul_comm]
      _ ≤ ∑ p ∈ bad, f p * (G.pathLatency f p - G.pathLatency f q₀) := sum_le_sum fun p hp => by
          obtain ⟨q, hq⟩ : ∃ q, G.pathLatency f q + β < G.pathLatency f p := by
            simpa only [bad, mem_sdiff, mem_univ, true_and, mem_approxBestPaths, not_forall,
              not_le] using hp
          exact mul_le_mul_of_nonneg_left (by linarith [hq₀ q]) (hf.1.1 p)
      _ ≤ ∑ p, f p * (G.pathLatency f p - G.pathLatency f q₀) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ =>
            mul_nonneg (hf.1.1 p) (sub_nonneg.2 (hq₀ p))
      _ ≤ η := by
          simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum1, one_mul]
          change G.cost f - G.pathLatency f q₀ ≤ η
          linarith [((isApproxWardrop_unit_iff hr).1 hf).2 q₀]
  have hpart : ∑ p ∈ bad, f p + ∑ p ∈ G.approxBestPaths β f, f p = 1 := by
    rw [sum_sdiff (subset_univ _), hsum1]
  linarith [(le_div_iff₀' hβ).2 hbad_sum]

open Classical in
/-- **Per-day `(1 - δ)`-of-days, `(1 - δ)`-of-users convergence to approximate Wardrop equilibrium**
([BlumMansour2007AGT], Section 4.7, pp. 97–98, following Blum, Even-Dar and Ligett, 2006): in a
single-commodity unit-rate network with nondecreasing `L`-Lipschitz latencies on `[0, ∞)` (`L ≥ 0`),
if daily feasible flows `f 0, …, f (T - 1)` have average external regret at most `ε` (`T > 0`),
then for every `δ > 0` satisfying `ε + 4 * √(|E| * L * ε) ≤ δ ^ 3`, at least a `1 - δ` fraction of
days `t < T` have the property that at least a `1 - δ` fraction of users on day `t` experience
travel time at most `δ` larger than the best path for day `t`. -/
theorem card_daily_user_approx_wardrop_ge_of_lipschitz [Fintype E]
    {G : NonatomicCongestionGame Unit P E} (hr : G.rate () = 1) {L : ℝ} (_hL : 0 ≤ L)
    (hm : ∀ e, MonotoneOn (G.latency e) (Set.Ici 0))
    (hlip : ∀ e x y, 0 ≤ x → x ≤ y → G.latency e y - G.latency e x ≤ L * (y - x))
    {f : ℕ → P → ℝ} {T : ℕ} {ε δ : ℝ} (hδ : 0 < δ)
    (hδ3 : ε + 4 * √((Fintype.card E : ℝ) * L * ε) ≤ δ ^ 3)
    (hreg : G.HasAvgRegretLe f T ε) :
    1 - δ ≤
      (((range T).filter fun t =>
          1 - δ ≤ ∑ p ∈ G.approxBestPaths δ (f t), f t p).card : ℝ) / T := by
  have hT := hreg.1
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have hf0_sum : ∑ p, f 0 p = 1 := by
    simpa only [eq_iff_true_of_subsingleton, filter_true, hr] using (hreg.2.1 0 hT).2 ()
  have hdays := card_isApproxWardrop_ge_of_lipschitz hm hlip (pow_pos hδ 2) hreg
  rw [hf0_sum, mul_one] at hdays
  have hfrac_le : (ε + 4 * √((Fintype.card E : ℝ) * L * ε)) / δ ^ 2 ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    linarith [show δ * δ ^ 2 = δ ^ 3 by ring]
  have hsub : (range T).filter (fun t => G.IsApproxWardrop (δ ^ 2) (f t)) ⊆
      (range T).filter fun t => 1 - δ ≤ ∑ p ∈ G.approxBestPaths δ (f t), f t p := by
    intro t ht
    obtain ⟨htr, htw⟩ := mem_filter.1 ht
    refine mem_filter.2 ⟨htr, ?_⟩
    have husr := sum_within_excessLatency_ge_of_isApproxWardrop_unit hr hδ htw
    rwa [show δ ^ 2 / δ = δ by field_simp [hδ.ne']] at husr
  have hcard_le :
      (((range T).filter fun t => G.IsApproxWardrop (δ ^ 2) (f t)).card : ℝ) / T ≤
      (((range T).filter fun t =>
          1 - δ ≤ ∑ p ∈ G.approxBestPaths δ (f t), f t p).card : ℝ) / T := by
    gcongr
  linarith

end BoundedSlopeNonlinear

end NonatomicCongestionGame

end Cslib.GameTheory
