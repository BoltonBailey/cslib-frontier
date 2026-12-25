/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.InnerProductSpace.MetricProjection
import CslibFrontier.Foundations.Topology.NonnegSumCompact
import CslibFrontier.Probability.Minimax
import CslibFrontier.Tactic.LinarithCast

/-!
# Finite-horizon Blackwell approachability for convex sets

Formalizes **finite-horizon pointwise-in-`T` `L²`/`L¹`/Markov Blackwell approachability** for
convex sets (after [Blackwell1956]) in vector-valued repeated games with finite action sets
`I, J` and deterministic vector payoffs `m : I → J → E` into a real inner product space `E`,
targeting a nonempty complete convex set `S : Set E`, against deterministic adaptive adversaries
`adv : List I → J`.

In the classic characterization (`satisfiesResponseCondition_iff_halfspace`), the following two
conditions on `(m, S)` are equivalent (without assuming finite dimensionality or completeness of
`E`):

* **Response condition** (`SatisfiesResponseCondition m S`): for every mixed adversary strategy
  `q ∈ Δ(J)`, there exists a mixed learner strategy `p ∈ Δ(I)` such that the bilinear expected
  payoff `∑ i, ∑ j, (p i * q j) • m i j` lies in `S`.
* **Halfspace condition** (`SatisfiesHalfspaceCondition m S`): every closed halfspace
  `{x | ⟪w, x⟫ ≤ c}` containing `S` is forceable, i.e., there exists `p ∈ Δ(I)` such that
  `⟪w, ∑ i, p i • m i j⟫ ≤ c` for every pure action `j : J`.

The forward direction applies von Neumann's minimax theorem
(`Convexity.StdSimplex.exists_forall_sum_le_of_forall_exists_sum_le`) to the scalar game
`M i j = ⟪w, m i j⟫`; the converse derives the separating hyperplane `w = c* - Π_S(c*)` from the
nearest-pair variational inequality using `Cslib.metricProjection` on compact convex
`{m(p, q) | p ∈ Δ(I)}`.

We establish both quantitative directions of approachability:

* **Deterministic (expected-payoff) and cone bounds** (`blackwell_dist_sq_le_sum`,
  `blackwell_dist_le_div_sqrt`, `blackwell_cone_dist_le`): a single round-by-round potential
  recursion bounds the distance of the running average `vecAvg v T` to `S`. For an arbitrary
  nonempty complete convex `S` containing `s₀` with `‖v t - s₀‖ ≤ R`, the rate is `2 * R / √T`
  (works even for unbounded `S`, such as the nonpositive orthant). When `S` is a convex cone,
  Moreau scaling removes the reference offset and improves the rate to `R / √T`.
* **Finite-horizon randomized pure-action play against deterministic adaptive adversaries**
  (`ApproachStrategy`, `expectHistory`, `blackwell_expect_dist_sq_le`, `blackwell_expect_dist_le`,
  `blackwell_prob_dist_ge_le`): against *any* deterministic adaptive adversary `adv : List I → J`
  observing the learner's realized pure actions `h : List I` (stored most-recent-first) with
  deterministic vector payoffs `m : I → J → E`, any supporting-halfspace strategy (in particular
  the non-constructive `FeedbackRule` from `exists_approachStrategy_of_response`) achieves the
  pointwise-in-`T` finite-horizon bounds `𝔼[dist(x̄_T, S) ^ 2] ≤ 4 * R ^ 2 / T`,
  `𝔼[dist(x̄_T, S)] ≤ 2 * R / √T`, and the Markov tail
  `Pr[dist(x̄_T, S) ≥ ε] ≤ 4 * R ^ 2 / (T * ε ^ 2)` for each fixed `T ≥ 1`.
* **Finite-horizon necessity (non-approachability)** (`exists_nonapproachable_dist_ge`,
  `exists_adaptive_nonapproachable_expect_dist_ge`): if `¬ SatisfiesResponseCondition m S`, some
  stationary mixed adversary `q ∈ Δ(J)` and gap `δ > 0` force both the open-loop expected-payoff
  lower bound `dist(vecAvg_T, S) ≥ δ` across all sequences `p : ℕ → I → ℝ` in `Δ(I)` and, via
  convexity of `distToSet S` (`convexOn_univ_distToSet`) and Jensen's inequality, the causal
  adaptive `L¹` lower bound `𝔼[dist(x̄_T, S)] ≥ δ` across all horizons `T ≥ 1` and all causal
  randomized strategies `JointStrategy I J` over `List (I × J)` (including `FeedbackRule I E`).

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.Blackwell.vecAvg`: running average
  `(T : ℝ)⁻¹ • ∑ t < T, v t`.
* `Cslib.MachineLearning.OnlineLearning.Blackwell.expectedPayoff`: bilinear payoff
  `∑ i, p i • m i j`.
* `Cslib.MachineLearning.OnlineLearning.Blackwell.SatisfiesResponseCondition`: mixed response
  condition (`∀ q ∈ Δ(J), ∃ p ∈ Δ(I), m(p, q) ∈ S`).
* `Cslib.MachineLearning.OnlineLearning.Blackwell.SatisfiesHalfspaceCondition`: every closed
  halfspace containing `S` is forceable by some `p ∈ Δ(I)`.
* `Cslib.MachineLearning.OnlineLearning.Blackwell.ApproachStrategy`: randomized adaptive-history
  learner outputting a distribution on `I`.
* `Cslib.MachineLearning.OnlineLearning.Blackwell.FeedbackRule`: stationary adversary-independent
  rule selecting mixed weights from the current average payoff `y : E`.
* `Cslib.MachineLearning.OnlineLearning.Blackwell.expectHistory`: exact `T`-round expectation over
  realized action histories of length `T`.
* `Cslib.MachineLearning.OnlineLearning.Blackwell.sumPayoff`: realized cumulative vector payoff
  along a reverse-ordered history `h : List I`.
* `Cslib.MachineLearning.OnlineLearning.Blackwell.JointStrategy`,
  `Cslib.MachineLearning.OnlineLearning.Blackwell.expectJointHistory`,
  `Cslib.MachineLearning.OnlineLearning.Blackwell.expectJointHistoryVec`,
  `Cslib.MachineLearning.OnlineLearning.Blackwell.sumJointPayoff`,
  `Cslib.MachineLearning.OnlineLearning.Blackwell.marginalProb`: causal adaptive randomized
  strategies over realized joint play `List (I × J)` against stationary `q ∈ Δ(J)`.

## Main results

* `Cslib.MachineLearning.OnlineLearning.Blackwell.satisfiesResponseCondition_iff_halfspace`:
  equivalence of the response and halfspace conditions for complete convex sets.
* `Cslib.MachineLearning.OnlineLearning.Blackwell.blackwell_dist_sq_le_sum`,
  `Cslib.MachineLearning.OnlineLearning.Blackwell.blackwell_dist_le_div_sqrt`: deterministic
  Euclidean potential and `2 * R / √T` rate.
* `Cslib.MachineLearning.OnlineLearning.Blackwell.blackwell_cone_dist_le`: tight `R / √T` rate
  for complete convex cones.
* `Cslib.MachineLearning.OnlineLearning.Blackwell.blackwell_expect_dist_sq_le`,
  `Cslib.MachineLearning.OnlineLearning.Blackwell.blackwell_expect_dist_le`,
  `Cslib.MachineLearning.OnlineLearning.Blackwell.blackwell_prob_dist_ge_le`: finite-horizon
  pointwise-in-`T` `L²`, `L¹`, and Markov probability bounds against deterministic adaptive
  adversaries with deterministic payoffs.
* `Cslib.MachineLearning.OnlineLearning.Blackwell.exists_approachStrategy_of_response`:
  non-constructive existence of a stationary `FeedbackRule` achieving finite-horizon
  pointwise-in-`T` `L²`/`L¹`/Markov Blackwell approachability for convex sets against deterministic
  adaptive adversaries with deterministic payoffs under `SatisfiesResponseCondition`.
* `Cslib.MachineLearning.OnlineLearning.Blackwell.exists_nonapproachable_dist_ge`,
  `Cslib.MachineLearning.OnlineLearning.Blackwell.exists_adaptive_nonapproachable_expect_dist_ge`:
  open-loop expected-payoff and causal adaptive `L¹` finite-horizon necessity converses (after
  [Blackwell1956]) when `SatisfiesResponseCondition` fails.

## Scope and deviations from Blackwell (1956)

Four material deviations separate the finite-horizon theorems in this module from the classical
infinite-horizon statement of [Blackwell1956]:

1. **Pointwise-in-`T` finite-horizon `L²`/`L¹`/Markov bounds (not uniform almost-sure
   approachability):** the forward bounds hold for each fixed horizon `T ≥ 1`
   (`𝔼[dist(x̄_T, S) ^ 2]`, `𝔼[dist(x̄_T, S)]`, and `Pr[dist(x̄_T, S) ≥ ε]`), rather than uniform
   almost-sure / pathwise tail approachability `Pr[∃ t ≥ N₀, dist(x̄_t, S) ≥ ε] < ε` over an
   infinite-horizon play space.
2. **Deterministic adaptive adversaries and deterministic vector payoffs (sufficiency):** in the
   sufficiency bounds, the adversary is a deterministic map `adv : List I → J` of past realized
   learner actions and the payoff matrix `m : I → J → E` yields deterministic vectors, rather than
   randomized adversaries and random vector-valued payoffs.
3. **Non-constructive feedback rule:** `exists_approachStrategy_of_response` selects `rule.prob`
   via `Classical.choose` from `halfspace_of_response` (von Neumann minimax) and
   `metricProjection`, rather than constructing an explicit computable strategy.
4. **Open-loop expected-payoff vs adaptive `L¹` vs infinite-horizon almost-sure necessity:**
   `exists_nonapproachable_dist_ge` (after [Blackwell1956]) lower-bounds the distance of the
   deterministic time-averaged bilinear payoff `vecAvg (fun t => bilinearPayoff m (p t) q) T` for
   open-loop sequences `p : ℕ → I → ℝ` in `Δ(I)`. From this, convexity of `distToSet S` and
   Jensen's inequality yield `exists_adaptive_nonapproachable_expect_dist_ge` (after
   [Blackwell1956]), proving `δ ≤ 𝔼[distToSet S (T⁻¹ • ∑_{t < T} m i_t j_t)]` for all causal
   adaptive randomized strategies `List (I × J) → Δ(I)` (including `ApproachStrategy` and
   `FeedbackRule`) against stationary `q ∈ Δ(J)`. Unlike [Blackwell1956], which constructs an
   infinite-horizon play measure and proves almost-sure pathwise non-approachability, both
   necessity theorems here are pointwise-in-`T` finite-horizon bounds.

## References

* [D. Blackwell, *An analog of the minimax theorem for vector payoffs*][Blackwell1956]
-/

public section

open Finset Real
open Cslib.ForMathlib (isCompact_nonneg_sum_eq_one)
open scoped RealInnerProductSpace

namespace Cslib.MachineLearning.OnlineLearning.Blackwell

section Potential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Running average `(T : ℝ)⁻¹ • ∑ t ∈ range T, v t` of a vector sequence over `T` rounds. -/
@[expose] noncomputable def vecAvg (v : ℕ → E) (T : ℕ) : E :=
  ((T : ℝ)⁻¹) • ∑ t ∈ range T, v t

@[simp] theorem vecAvg_zero (v : ℕ → E) : vecAvg v 0 = 0 := by
  simp [vecAvg]

theorem smul_vecAvg (v : ℕ → E) {T : ℕ} (hT : 0 < T) :
    (T : ℝ) • vecAvg v T = ∑ t ∈ range T, v t := by
  simp [vecAvg, smul_smul, Nat.cast_ne_zero.mpr hT.ne']

/-- Rescaling a difference by a positive factor `c`: `‖X - c • Y‖ = c * ‖c⁻¹ • X - Y‖`. -/
private theorem norm_sub_smul_eq_mul {c : ℝ} (hc : 0 < c) (X Y : E) :
    ‖X - c • Y‖ = c * ‖c⁻¹ • X - Y‖ := by
  rw [← norm_smul_of_nonneg hc.le, smul_sub, smul_inv_smul₀ hc.ne']

/-- Within distance `R` of `s₀ ∈ S`, both `a` and the projection of any `x` within `R` of `s₀`
are close: `‖a - Π_S x‖ ≤ 2 * R`. -/
private theorem norm_sub_metricProjection_le_two_mul {S : Set E} (hc : IsComplete S)
    (hS : Convex ℝ S) {s₀ : E} (hs₀ : s₀ ∈ S) {a x : E} {R : ℝ} (ha : ‖a - s₀‖ ≤ R)
    (hx : ‖x - s₀‖ ≤ R) : ‖a - metricProjection S x‖ ≤ 2 * R := by
  have := norm_sub_rev s₀ (metricProjection S x)
  linarith [norm_sub_le_norm_sub_add_norm_sub a s₀ (metricProjection S x),
    norm_metricProjection_sub_le hc hS x hs₀]

/-- Nearest-point distance in an inner product space scales positively with the target, for
`t • vecAvg` comparisons. -/
private theorem sum_sub_smul_metricProjection_le {S : Set E} (hc : IsComplete S) (hS : Convex ℝ S)
    {s : E} (hs : s ∈ S) (X : E) {n : ℕ} (hn : 0 < n) :
    ‖X - (n : ℝ) • metricProjection S ((n : ℝ)⁻¹ • X)‖ ≤ ‖X - (n : ℝ) • s‖ := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [norm_sub_smul_eq_mul hn', norm_sub_smul_eq_mul hn']
  exact mul_le_mul_of_nonneg_left (distToSet_le_norm_sub hc hS hs _) hn'.le

/-- One-step quadratic expansion of the scaled projection residual `(k + 1) • distToSet` around
`s = metricProjection S (k⁻¹ • X)`, shared by deterministic and randomized Blackwell bounds. -/
private theorem norm_add_sub_smul_metricProjection_sq_le {S : Set E} (hc : IsComplete S)
    (hS : Convex ℝ S) {s₀ : E} (hs₀ : s₀ ∈ S) (X w : E) (k : ℕ) :
    let s := metricProjection S ((k : ℝ)⁻¹ • X)
    ‖(X + w) - ((k + 1 : ℕ) : ℝ) • metricProjection S (((k + 1 : ℕ) : ℝ)⁻¹ • (X + w))‖ ^ 2 ≤
      ‖X - (k : ℝ) • s‖ ^ 2 + 2 * ⟪X - (k : ℝ) • s, w - s⟫ + ‖w - s‖ ^ 2 := by
  intro s
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (sum_sub_smul_metricProjection_le hc hS (metricProjection_mem ⟨s₀, hs₀⟩ hc hS ((k : ℝ)⁻¹ • X))
      (X + w) k.succ_pos) 2).trans_eq ?_
  rw [show (X + w) - ((k + 1 : ℕ) : ℝ) • s = (X - (k : ℝ) • s) + (w - s) by
    rw [Nat.cast_succ, add_smul, one_smul]
    abel, norm_add_sq_real]

/-- **Core quadratic Blackwell recursion**: if each vector `v t` (`1 ≤ t < T`) satisfies the
supporting-halfspace condition `⟪vecAvg v t - s_t, v t - s_t⟫ ≤ 0` where
`s_t = metricProjection S (vecAvg v t)`, then for any initial reference `s₀ ∈ S`,
`T ^ 2 * distToSet S (vecAvg v T) ^ 2 ≤ ∑ t < T, ‖v t - s_t‖ ^ 2`. -/
theorem blackwell_dist_sq_le_sum {S : Set E} (hc : IsComplete S) (hS : Convex ℝ S)
    {s₀ : E} (hs₀ : s₀ ∈ S) (v : ℕ → E) (T : ℕ)
    (hstep : ∀ t, 0 < t → t < T →
      let s := metricProjection S (vecAvg v t)
      ⟪vecAvg v t - s, v t - s⟫ ≤ 0) :
    ‖(∑ t ∈ range T, v t) - (T : ℝ) • metricProjection S (vecAvg v T)‖ ^ 2 ≤
      ∑ t ∈ range T,
        ‖v t - (if t = 0 then s₀ else metricProjection S (vecAvg v t))‖ ^ 2 := by
  induction T with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simpa [vecAvg, distToSet] using pow_le_pow_left₀ (distToSet_nonneg S _)
        (distToSet_le_norm_sub hc hS hs₀ (v 0)) 2
    · have hinner : ⟪(∑ t ∈ range k, v t) - (k : ℝ) • metricProjection S (vecAvg v k),
          v k - metricProjection S (vecAvg v k)⟫ ≤ 0 := by
        rw [← smul_vecAvg v hkpos, ← smul_sub, real_inner_smul_left]
        exact mul_nonpos_of_nonneg_of_nonpos k.cast_nonneg (hstep k hkpos k.lt_succ_self)
      have hquad := norm_add_sub_smul_metricProjection_sq_le hc hS hs₀ (∑ t ∈ range k, v t) (v k) k
      have hih := ih fun t ht1 ht2 => hstep t ht1 (Nat.lt_succ_of_lt ht2)
      simp only [vecAvg, sum_range_succ, hkpos.ne', ↓reduceIte] at hinner hquad hih ⊢
      linarith

/-- Bounding the projection offset `‖v t - Π_S(vecAvg v t)‖ ≤ 2 * R` using only a fixed base
point `s₀ ∈ S` with `‖v s - s₀‖ ≤ R` (so `S` need *not* be bounded). -/
private theorem norm_sub_metricProjection_vecAvg_le {S : Set E} (hc : IsComplete S)
    (hS : Convex ℝ S) {s₀ : E} (hs₀ : s₀ ∈ S) {v : ℕ → E} {R : ℝ} {t : ℕ} (ht : 0 < t)
    (hR : ∀ s ≤ t, ‖v s - s₀‖ ≤ R) :
    ‖v t - metricProjection S (vecAvg v t)‖ ≤ 2 * R := by
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  refine norm_sub_metricProjection_le_two_mul hc hS hs₀ (hR t le_rfl)
    (le_of_mul_le_mul_left ?_ htpos)
  rw [← norm_smul_of_nonneg htpos.le, smul_sub, smul_vecAvg v ht, Nat.cast_smul_eq_nsmul,
    show t • s₀ = ∑ _ ∈ range t, s₀ by simp, ← sum_sub_distrib]
  exact (norm_sum_le_of_le _ fun s hs => hR s (mem_range.mp hs).le).trans_eq (by simp)

/-- **Deterministic `2 * R / √T` Blackwell approachability rate**: works for arbitrary (possibly
unbounded) complete convex `S` containing `s₀`, whenever `‖v t - s₀‖ ≤ R` and each `v t` (`t ≥ 1`)
lies in the supporting halfspace `⟪vecAvg v t - s_t, v t - s_t⟫ ≤ 0`. -/
theorem blackwell_dist_le_div_sqrt {S : Set E} (hc : IsComplete S) (hS : Convex ℝ S)
    {s₀ : E} (hs₀ : s₀ ∈ S) {v : ℕ → E} {R : ℝ} (hRnn : 0 ≤ R) {T : ℕ} (hT : 0 < T)
    (hR : ∀ t < T, ‖v t - s₀‖ ≤ R)
    (hstep : ∀ t, 0 < t → t < T →
      let s := metricProjection S (vecAvg v t)
      ⟪vecAvg v t - s, v t - s⟫ ≤ 0) :
    distToSet S (vecAvg v T) ≤ 2 * R / Real.sqrt T := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsq := (blackwell_dist_sq_le_sum hc hS hs₀ v T hstep).trans <|
    (sum_le_sum fun t ht => pow_le_pow_left₀ (norm_nonneg _) (show _ ≤ 2 * R by
      split_ifs with ht0
      · linarith [hR t (mem_range.mp ht)]
      · exact norm_sub_metricProjection_vecAvg_le hc hS hs₀ (Nat.pos_of_ne_zero ht0)
          fun s hs => hR s (hs.trans_lt (mem_range.mp ht))) 2).trans_eq
      (by simp : _ = (T : ℝ) * (2 * R) ^ 2)
  rw [← smul_vecAvg v hT, ← smul_sub, norm_smul_of_nonneg hTpos.le, mul_pow] at hsq
  refine le_of_pow_le_pow_left₀ two_ne_zero (div_nonneg (by linarith) (Real.sqrt_nonneg _)) ?_
  rw [div_pow, Real.sq_sqrt hTpos.le, le_div_iff₀ hTpos, distToSet]
  nlinarith only [hsq, hTpos]

/-- **Tight quadratic recursion for complete convex cones**: when `S` contains `0` and is closed
under nonnegative scalar multiplication, dropping the projection shift gives the unaveraged bound
`distToSet S (∑ t < T, v t) ^ 2 ≤ ∑ t < T, ‖v t‖ ^ 2` (saving a factor of `2` over general convex
sets). -/
theorem blackwell_cone_dist_sq_le_sum {S : Set E} (hc : IsComplete S) (hS : Convex ℝ S)
    (hzero : (0 : E) ∈ S) (v : ℕ → E) (T : ℕ)
    (hstep : ∀ t < T,
      let X := ∑ s ∈ range t, v s
      ⟪X - metricProjection S X, v t⟫ ≤ 0) :
    distToSet S (∑ t ∈ range T, v t) ^ 2 ≤ ∑ t ∈ range T, ‖v t‖ ^ 2 := by
  induction T with
  | zero => simp [distToSet_eq_zero_of_mem hc hS hzero]
  | succ k ih =>
    set X := ∑ t ∈ range k, v t
    have hmin : distToSet S (X + v k) ^ 2 ≤ ‖(X + v k) - metricProjection S X‖ ^ 2 :=
      pow_le_pow_left₀ (distToSet_nonneg S _)
        (distToSet_le_norm_sub hc hS (metricProjection_mem ⟨0, hzero⟩ hc hS X) (X + v k)) 2
    rw [add_sub_right_comm, norm_add_sq_real] at hmin
    simp only [distToSet, sum_range_succ] at ih hmin ⊢
    linarith [ih fun t ht => hstep t (Nat.lt_succ_of_lt ht), hstep k k.lt_succ_self]

/-- Square-root form of `blackwell_cone_dist_sq_le_sum` (`distToSet S (∑ t < T, v t) ≤ R * √T`). -/
theorem blackwell_cone_dist_le {S : Set E} (hc : IsComplete S) (hS : Convex ℝ S)
    (hzero : (0 : E) ∈ S) {v : ℕ → E} {R : ℝ} (hRnn : 0 ≤ R) (T : ℕ)
    (hR : ∀ t < T, ‖v t‖ ≤ R)
    (hstep : ∀ t < T,
      let X := ∑ s ∈ range t, v s
      ⟪X - metricProjection S X, v t⟫ ≤ 0) :
    distToSet S (∑ t ∈ range T, v t) ≤ R * Real.sqrt T := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hRnn (Real.sqrt_nonneg _)) ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]
  exact (blackwell_cone_dist_sq_le_sum hc hS hzero v T hstep).trans <|
    (sum_le_sum fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hR t (mem_range.mp ht)) 2).trans_eq
      (by simp [mul_comm])

end Potential

section Conditions

variable {I J E : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Expected vector payoff `∑ i, p i • m i j` when the row player plays mixed weights `p` against
pure column action `j`. -/
@[expose] noncomputable def expectedPayoff (m : I → J → E) (p : I → ℝ) (j : J) : E :=
  ∑ i, p i • m i j

/-- Bilinear expected vector payoff `∑ i, ∑ j, (p i * q j) • m i j`. -/
@[expose] noncomputable def bilinearPayoff (m : I → J → E) (p : I → ℝ) (q : J → ℝ) : E :=
  ∑ i, ∑ j, (p i * q j) • m i j

theorem bilinearPayoff_eq_sum_row (m : I → J → E) (p : I → ℝ) (q : J → ℝ) :
    bilinearPayoff m p q = ∑ i, p i • ∑ j, q j • m i j := by
  simp only [bilinearPayoff, smul_sum, smul_smul]

theorem bilinearPayoff_eq_sum_col (m : I → J → E) (p : I → ℝ) (q : J → ℝ) :
    bilinearPayoff m p q = ∑ j, q j • expectedPayoff m p j := by
  simp only [bilinearPayoff, expectedPayoff, smul_sum, smul_smul, mul_comm (q _)]
  rw [Finset.sum_comm]

/-- **Blackwell's response condition**: for every mixed column strategy `q ∈ Δ(J)`, there exists a
mixed row strategy `p ∈ Δ(I)` placing the expected vector payoff `bilinearPayoff m p q` in `S`. -/
@[expose] def SatisfiesResponseCondition (m : I → J → E) (S : Set E) : Prop :=
  ∀ q : J → ℝ, (∀ j, 0 ≤ q j) → ∑ j, q j = 1 →
    ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ bilinearPayoff m p q ∈ S

/-- **Blackwell's halfspace condition**: every closed halfspace `{x | ⟪w, x⟫ ≤ c}` containing `S`
is forceable by some mixed row strategy `p ∈ Δ(I)` against all pure column actions `j : J`. -/
@[expose] def SatisfiesHalfspaceCondition (m : I → J → E) (S : Set E) : Prop :=
  ∀ (w : E) (c : ℝ), (∀ s ∈ S, ⟪w, s⟫ ≤ c) →
    ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∀ j, ⟪w, expectedPayoff m p j⟫ ≤ c

/-- The attainable payoff set `C_q = {m(p, q) | p ∈ Δ(I)}` is nonempty, convex, and compact. -/
private theorem attainable_compact_convex [Nonempty I] (m : I → J → E) (q : J → ℝ) :
    let C : Set E := (fun p : I → ℝ => bilinearPayoff m p q) ''
      {p : I → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}
    C.Nonempty ∧ Convex ℝ C ∧ IsCompact C := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty I›
  refine ⟨⟨_, ⟨Pi.single i₀ 1, ⟨Pi.single_nonneg.mpr zero_le_one, by simp⟩, rfl⟩⟩, ?_,
    isCompact_nonneg_sum_eq_one.image (by
      simp only [bilinearPayoff_eq_sum_row]
      fun_prop)⟩
  rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ a b ha hb hab
  exact ⟨a • p + b • p', ⟨fun i => add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hp'.1 i)),
      by simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
        hp.2, hp'.2, mul_one] using hab⟩, by
    simp only [bilinearPayoff_eq_sum_row, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
      mul_smul, sum_add_distrib, ← smul_sum]⟩

/-- Von Neumann minimax implies **Blackwell's halfspace condition** from the **response condition**
[Blackwell1956]. -/
theorem halfspace_of_response [Nonempty I] {m : I → J → E} {S : Set E}
    (hresp : SatisfiesResponseCondition m S) :
    SatisfiesHalfspaceCondition m S := by
  intro w c hS_half
  obtain ⟨p, hp⟩ := Convexity.StdSimplex.exists_forall_sum_le_of_forall_exists_sum_le
      (fun i j => ⟪w, m i j⟫) fun q => by
    obtain ⟨p, hp0, hp1, hpS⟩ := hresp q.weights q.nonneg (by simp)
    obtain ⟨i₀, -, hi₀⟩ :=
      univ.exists_min_image (fun i => ∑ j, q.weights j * ⟪w, m i j⟫) univ_nonempty
    exact ⟨i₀, (show ∑ j, q.weights j * ⟪w, m i₀ j⟫ ≤ ∑ i, p i * ∑ j, q.weights j * ⟪w, m i j⟫ by
      simpa only [← sum_mul, hp1, one_mul] using
        sum_le_sum (s := univ) fun i _ =>
          mul_le_mul_of_nonneg_left (hi₀ i (mem_univ i)) (hp0 i)).trans
        (by simpa only [bilinearPayoff_eq_sum_row, inner_sum, real_inner_smul_right] using
          hS_half _ hpS)⟩
  exact ⟨p.weights, p.nonneg, by simp, fun j => by
    simpa only [expectedPayoff, inner_sum, real_inner_smul_right] using hp j⟩

/-- **Blackwell's characterization theorem for convex sets** [Blackwell1956]: for a nonempty
complete convex set `S` in a real inner product space `E`, `SatisfiesResponseCondition m S` holds
iff `SatisfiesHalfspaceCondition m S` holds. -/
theorem satisfiesResponseCondition_iff_halfspace [Nonempty I]
    {m : I → J → E} {S : Set E} (hSne : S.Nonempty) (hSc : IsComplete S) (hScvx : Convex ℝ S) :
    SatisfiesResponseCondition m S ↔ SatisfiesHalfspaceCondition m S := by
  refine ⟨halfspace_of_response, fun hhalf q hq0 hq1 => ?_⟩
  by_contra hnot
  obtain ⟨hCne, hCcvx, hCcmp⟩ := attainable_compact_convex m q
  obtain ⟨c₀, δ, _, hδ, _, hS_le, hC_ge⟩ :=
    exists_strict_sep_compact_complete hCne hCcmp hCcvx hSne hSc hScvx
      (Set.disjoint_left.mpr fun _ ⟨p, ⟨hp0, hp1⟩, hpeq⟩ hxS =>
        hnot ⟨p, hp0, hp1, by simpa only [hpeq] using hxS⟩)
  obtain ⟨p, hp0, hp1, hp_half⟩ := hhalf _ _ hS_le
  have hlow := hC_ge _ ⟨p, ⟨hp0, hp1⟩, rfl⟩
  simp only [bilinearPayoff_eq_sum_col, inner_sum, real_inner_smul_right] at hlow
  linarith [sq_pos_of_pos hδ,
    (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hp_half j) (hq0 j)).trans_eq
      (by rw [← sum_mul, hq1, one_mul])]

/-- **Open-loop expected-payoff finite-horizon necessity** (after [Blackwell1956]): if
`¬ SatisfiesResponseCondition m S` for a nonempty complete convex set `S`, then there exist a
stationary mixed adversary strategy `q ∈ Δ(J)` and a gap `δ > 0` such that *every* horizon `T ≥ 1`
and *every* open-loop sequence of mixed row strategies `p t ∈ Δ(I)` has
`δ ≤ distToSet S (vecAvg (fun t => bilinearPayoff m (p t) q) T)`. For causal adaptive randomized
learners over realized joint play histories `List (I × J)`, see
`exists_adaptive_nonapproachable_expect_dist_ge`. -/
theorem exists_nonapproachable_dist_ge [Nonempty I] {m : I → J → E} {S : Set E}
    (hSne : S.Nonempty) (hSc : IsComplete S) (hScvx : Convex ℝ S)
    (hfail : ¬ SatisfiesResponseCondition m S) :
    ∃ (q : J → ℝ) (δ : ℝ),
      (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1 ∧ 0 < δ ∧
      ∀ (T : ℕ), 0 < T →
        ∀ (p : ℕ → I → ℝ), (∀ t < T, (∀ i, 0 ≤ p t i) ∧ ∑ i, p t i = 1) →
          δ ≤ distToSet S (vecAvg (fun t => bilinearPayoff m (p t) q) T) := by
  simp only [SatisfiesResponseCondition, not_forall, not_exists, not_and] at hfail
  obtain ⟨q, hq0, hq1, hq_out⟩ := hfail
  obtain ⟨hCne, hCcvx, hCcmp⟩ := attainable_compact_convex m q
  obtain ⟨_, δ, _, hδ, hmin, _, _⟩ :=
    exists_strict_sep_compact_complete hCne hCcmp hCcvx hSne hSc hScvx
      (Set.disjoint_left.mpr fun _ ⟨p, ⟨hp0, hp1⟩, hpeq⟩ => hpeq ▸ hq_out p hp0 hp1)
  refine ⟨q, δ, hq0, hq1, hδ, fun T hT p hp => ?_⟩
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  let pbar : I → ℝ := fun i => (T : ℝ)⁻¹ * ∑ t ∈ range T, p t i
  refine (show vecAvg (fun t => bilinearPayoff m (p t) q) T = bilinearPayoff m pbar q by
      simp only [vecAvg, bilinearPayoff_eq_sum_row, pbar]
      rw [sum_comm, smul_sum]
      exact sum_congr rfl fun i _ => by rw [← sum_smul, smul_smul]) ▸
    hmin _ ⟨pbar, ⟨fun i =>
      mul_nonneg (inv_nonneg.mpr hTpos.le) (sum_nonneg fun t ht => (hp t (mem_range.mp ht)).1 i), by
      simp only [pbar, ← mul_sum]
      rw [sum_comm, sum_congr rfl fun t ht => (hp t (mem_range.mp ht)).2]
      simp [hTpos.ne']⟩, rfl⟩

end Conditions

section AdaptiveRandomized

variable {I J E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A randomized causal strategy for repeated play: given the reverse-ordered history `h : List I`
of realized pure row actions played so far, selects a probability distribution over `I`. -/
structure ApproachStrategy (I : Type*) [Fintype I] where
  /-- Mixed action weights `prob h : I → ℝ` played after observing history `h`. -/
  prob : List I → I → ℝ
  /-- Every probability weight is nonnegative. -/
  nonneg : ∀ h i, 0 ≤ prob h i
  /-- Weights sum to `1` at every history. -/
  sum_eq_one : ∀ h, ∑ i, prob h i = 1

/-- Exact `t`-round expectation of a real-valued function `f : List I → ℝ` along randomized play
of `strat`, starting from prefix history `h : List I` (stored most-recent-first). -/
@[expose] noncomputable def expectHistory (strat : ApproachStrategy I) :
    ℕ → List I → (List I → ℝ) → ℝ
  | 0, h, f => f h
  | t + 1, h, f => ∑ i : I, strat.prob h i * expectHistory strat t (i :: h) f

theorem expectHistory_const (strat : ApproachStrategy I) (t : ℕ) (h : List I) (c : ℝ) :
    expectHistory strat t h (fun _ => c) = c := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih => simp only [expectHistory, ih, ← sum_mul, strat.sum_eq_one, one_mul]

theorem expectHistory_add (strat : ApproachStrategy I) (t : ℕ) (h : List I)
    (f g : List I → ℝ) :
    expectHistory strat t h (fun x => f x + g x) =
      expectHistory strat t h f + expectHistory strat t h g := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih => simp only [expectHistory, ih, mul_add, sum_add_distrib]

theorem expectHistory_smul (strat : ApproachStrategy I) (t : ℕ) (h : List I)
    (c : ℝ) (f : List I → ℝ) :
    expectHistory strat t h (fun x => c * f x) = c * expectHistory strat t h f := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih => simp only [expectHistory, ih, mul_sum, mul_left_comm c]

theorem expectHistory_mono (strat : ApproachStrategy I) {t : ℕ} {h : List I}
    {f g : List I → ℝ} (hfg : ∀ x, x.length = h.length + t → f x ≤ g x) :
    expectHistory strat t h f ≤ expectHistory strat t h g := by
  induction t generalizing h with
  | zero => exact hfg h rfl
  | succ t ih => exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
                    (ih fun x hx => hfg x (by grind [List.length_cons])) (strat.nonneg h i)

theorem expectHistory_nonneg (strat : ApproachStrategy I) {t : ℕ} {h : List I}
    {f : List I → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ expectHistory strat t h f := by
  simpa only [expectHistory_const] using
    expectHistory_mono strat (t := t) (h := h) (f := fun _ => 0) (g := f) fun x _ => hf x

/-- Discrete one-step expansion appending `expectHistory strat (t + 1) h f`. -/
theorem expectHistory_succ_right (strat : ApproachStrategy I) (t : ℕ) (h : List I)
    (f : List I → ℝ) :
    expectHistory strat (t + 1) h f =
      expectHistory strat t h (fun x => ∑ i : I, strat.prob x i * f (i :: x)) := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih => exact sum_congr rfl fun i _ => congrArg (strat.prob h i * ·) (ih (i :: h))

/-- Jensen / Cauchy–Schwarz inequality for `expectHistory`: `𝔼[f] ^ 2 ≤ 𝔼[f ^ 2]`. -/
theorem sq_expectHistory_le (strat : ApproachStrategy I) (t : ℕ) (h : List I)
    (f : List I → ℝ) :
    expectHistory strat t h f ^ 2 ≤ expectHistory strat t h (fun x => f x ^ 2) := by
  induction t generalizing h with
  | zero => simp [expectHistory]
  | succ t ih =>
    simpa only [expectHistory, smul_eq_mul] using
      (even_two.convexOn_pow.map_sum_le (t := univ) (w := strat.prob h)
        (p := fun i => expectHistory strat t (i :: h) f) (fun i _ => strat.nonneg h i)
        (strat.sum_eq_one h) fun _ _ => Set.mem_univ _).trans
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih (i :: h)) (strat.nonneg h i))

/-- Markov's inequality for `expectHistory`: `Pr[c ≤ f] ≤ 𝔼[f] / c` for nonnegative `f` and
`c > 0`. -/
theorem expectHistory_indicator_le (strat : ApproachStrategy I) (t : ℕ) (h : List I)
    (f : List I → ℝ) (hf : ∀ x, 0 ≤ f x) {c : ℝ} (hc : 0 < c) :
    expectHistory strat t h (fun x => if c ≤ f x then (1 : ℝ) else 0) ≤
      expectHistory strat t h f / c := by
  rw [le_div_iff₀ hc, mul_comm, ← expectHistory_smul]
  exact expectHistory_mono strat fun x _ => by split_ifs <;> linarith [hf x]

/-- Cumulative realized vector payoff along a reverse-ordered history `h : List I` against an
adaptive adversary `adv : List I → J` (at step `h`, the adversary sees the realized prefix `h` and
picks `adv h`). -/
@[expose] def sumPayoff (m : I → J → E) (adv : List I → J) : List I → E
  | [] => 0
  | i :: rest => sumPayoff m adv rest + m i (adv rest)

omit [Fintype I] [InnerProductSpace ℝ E] in
@[simp] theorem sumPayoff_nil (m : I → J → E) (adv : List I → J) :
    sumPayoff m adv [] = 0 := rfl

omit [Fintype I] [InnerProductSpace ℝ E] in
@[simp] theorem sumPayoff_cons (m : I → J → E) (adv : List I → J) (i : I) (h : List I) :
    sumPayoff m adv (i :: h) = sumPayoff m adv h + m i (adv h) := rfl

omit [Fintype I] in
private theorem norm_sumPayoff_sub_le (m : I → J → E) (adv : List I → J)
    {s₀ : E} {R : ℝ} (hR : ∀ i j, ‖m i j - s₀‖ ≤ R) (h : List I) :
    ‖sumPayoff m adv h - (h.length : ℝ) • s₀‖ ≤ (h.length : ℝ) * R := by
  induction h with
  | nil => simp
  | cons i rest ih =>
    simp only [sumPayoff_cons, List.length_cons, Nat.cast_succ, add_smul, one_smul]
    rw [show sumPayoff m adv rest + m i (adv rest) - ((rest.length : ℝ) • s₀ + s₀) =
        (sumPayoff m adv rest - (rest.length : ℝ) • s₀) + (m i (adv rest) - s₀) by abel]
    linarith [norm_add_le (sumPayoff m adv rest - (rest.length : ℝ) • s₀) (m i (adv rest) - s₀),
      hR i (adv rest)]

/-- One-step conditional expected increase of the scaled squared projection residual along a
nonempty history `h` of length `k > 0`. -/
private theorem blackwell_expect_sum_dist_sq_step {S : Set E} (hc : IsComplete S) (hS : Convex ℝ S)
    {s₀ : E} (hs₀ : s₀ ∈ S) (m : I → J → E) {R : ℝ} (hR : ∀ i j, ‖m i j - s₀‖ ≤ R)
    (strat : ApproachStrategy I) (adv : List I → J) {h : List I} {k : ℕ}
    (hkpos : 0 < k) (hh : h.length = k)
    (hstep :
      let y := (h.length : ℝ)⁻¹ • sumPayoff m adv h
      let s := metricProjection S y
      ⟪y - s, expectedPayoff m (strat.prob h) (adv h) - s⟫ ≤ 0) :
    ∑ i : I, strat.prob h i *
        ‖sumPayoff m adv (i :: h) -
          ((k + 1 : ℕ) : ℝ) • metricProjection S
            (((k + 1 : ℕ) : ℝ)⁻¹ • sumPayoff m adv (i :: h))‖ ^ 2 ≤
      ‖sumPayoff m adv h -
        (k : ℝ) • metricProjection S ((k : ℝ)⁻¹ • sumPayoff m adv h)‖ ^ 2 + (2 * R) ^ 2 := by
  have hkr : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
  set X := sumPayoff m adv h
  set s := metricProjection S ((k : ℝ)⁻¹ • X)
  have hys : ‖(k : ℝ)⁻¹ • X - s₀‖ ≤ R := le_of_mul_le_mul_left
    ((norm_sub_smul_eq_mul hkr X s₀).symm ▸ hh ▸ norm_sumPayoff_sub_le m adv hR h) hkr
  have hcross : ⟪X - (k : ℝ) • s, expectedPayoff m (strat.prob h) (adv h) - s⟫ ≤ 0 := by
    rw [← smul_inv_smul₀ hkr.ne' X, ← smul_sub, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hkr.le (by simpa only [hh] using hstep)
  refine (sum_le_sum (g := fun i => strat.prob h i *
      (‖X - (k : ℝ) • s‖ ^ 2 + 2 * ⟪X - (k : ℝ) • s, m i (adv h) - s⟫ + (2 * R) ^ 2))
    fun i _ => mul_le_mul_of_nonneg_left (by
      have hms := pow_le_pow_left₀ (norm_nonneg _)
        (norm_sub_metricProjection_le_two_mul hc hS hs₀ (hR i (adv h)) hys) 2
      simp only [sumPayoff_cons]
      linarith [norm_add_sub_smul_metricProjection_sq_le hc hS hs₀ X (m i (adv h)) k])
    (strat.nonneg h i)).trans ?_
  simp only [expectedPayoff, inner_sub_right, inner_sum, real_inner_smul_right, mul_add,
    mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, strat.sum_eq_one, one_mul,
    mul_left_comm (strat.prob h _) 2, ← mul_sum] at hcross ⊢
  linarith

/-- Scaled expected squared projection residual grows by at most `(2 * R) ^ 2` per round. -/
private theorem blackwell_expect_sum_dist_sq_le {S : Set E} (hc : IsComplete S) (hS : Convex ℝ S)
    {s₀ : E} (hs₀ : s₀ ∈ S) (m : I → J → E) {R : ℝ} (hRnn : 0 ≤ R)
    (hR : ∀ i j, ‖m i j - s₀‖ ≤ R) (strat : ApproachStrategy I) (adv : List I → J)
    (hstep : ∀ (h : List I), 0 < h.length →
      let y := (h.length : ℝ)⁻¹ • sumPayoff m adv h
      let s := metricProjection S y
      ⟪y - s, expectedPayoff m (strat.prob h) (adv h) - s⟫ ≤ 0) (t : ℕ) :
    expectHistory strat t []
      (fun h => ‖sumPayoff m adv h -
        (t : ℝ) • metricProjection S ((t : ℝ)⁻¹ • sumPayoff m adv h)‖ ^ 2) ≤
      (t : ℝ) * (2 * R) ^ 2 := by
  induction t with
  | zero => simp [expectHistory]
  | succ k ih =>
    rw [expectHistory_succ_right]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp only [expectHistory, zero_add, Nat.cast_one, inv_one, one_smul,
        sumPayoff_cons, sumPayoff_nil, one_mul]
      exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        ((distToSet_le_norm_sub hc hS hs₀ (m i (adv []))).trans
          (by linarith [hR i (adv [])] : _ ≤ 2 * R)) 2) (strat.nonneg [] i)).trans_eq
        (by rw [← sum_mul, strat.sum_eq_one, one_mul])
    · have hmono := expectHistory_mono strat (t := k) (h := []) fun h hh =>
        blackwell_expect_sum_dist_sq_step hc hS hs₀ m hR strat adv hkpos
          (Nat.zero_add k ▸ hh) (hstep h ((Nat.zero_add k ▸ hh) ▸ hkpos))
      rw [expectHistory_add, expectHistory_const] at hmono
      cast_linarith

/-- **Finite-horizon pointwise-in-`T` `L²` Blackwell squared-distance bound** (after
[Blackwell1956]): against a deterministic adaptive adversary `adv : List I → J` and deterministic
vector payoffs `m : I → J → E`, if at every nonempty history `h`, `strat.prob h` places the
expected vector payoff inside the supporting halfspace at
`s = metricProjection S (h.length⁻¹ • sumPayoff m adv h)`, then for every fixed horizon `T ≥ 1`,
`𝔼[distToSet S (T⁻¹ • sumPayoff m adv h) ^ 2] ≤ (2 * R) ^ 2 / T`. -/
theorem blackwell_expect_dist_sq_le {S : Set E} (hc : IsComplete S) (hS : Convex ℝ S)
    {s₀ : E} (hs₀ : s₀ ∈ S) (m : I → J → E) {R : ℝ} (hRnn : 0 ≤ R)
    (hR : ∀ i j, ‖m i j - s₀‖ ≤ R)
    (strat : ApproachStrategy I) (adv : List I → J)
    (hstep : ∀ (h : List I), 0 < h.length →
      let y := (h.length : ℝ)⁻¹ • sumPayoff m adv h
      let s := metricProjection S y
      ⟪y - s, expectedPayoff m (strat.prob h) (adv h) - s⟫ ≤ 0)
    (T : ℕ) (hT : 0 < T) :
    expectHistory strat T []
      (fun h => distToSet S ((T : ℝ)⁻¹ • sumPayoff m adv h) ^ 2) ≤
    (2 * R) ^ 2 / (T : ℝ) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hmul := blackwell_expect_sum_dist_sq_le hc hS hs₀ m hRnn hR strat adv hstep T
  simp only [norm_sub_smul_eq_mul hTpos, mul_pow, expectHistory_smul] at hmul
  rw [sq, mul_assoc] at hmul
  rw [le_div_iff₀' hTpos]
  exact le_of_mul_le_mul_left (by simpa only [distToSet, mul_pow] using hmul) hTpos

/-- Finite-horizon pointwise-in-`T` `L¹` expected distance bound `𝔼[dist(x̄_T, S)] ≤ 2 * R / √T`
via Cauchy–Schwarz/Jensen against deterministic adaptive adversaries with deterministic payoffs. -/
theorem blackwell_expect_dist_le {S : Set E} (hc : IsComplete S) (hS : Convex ℝ S)
    {s₀ : E} (hs₀ : s₀ ∈ S) (m : I → J → E) {R : ℝ} (hRnn : 0 ≤ R)
    (hR : ∀ i j, ‖m i j - s₀‖ ≤ R)
    (strat : ApproachStrategy I) (adv : List I → J)
    (hstep : ∀ (h : List I), 0 < h.length →
      let y := (h.length : ℝ)⁻¹ • sumPayoff m adv h
      let s := metricProjection S y
      ⟪y - s, expectedPayoff m (strat.prob h) (adv h) - s⟫ ≤ 0)
    (T : ℕ) (hT : 0 < T) :
    expectHistory strat T []
      (fun h => distToSet S ((T : ℝ)⁻¹ • sumPayoff m adv h)) ≤
      2 * R / Real.sqrt T := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (div_nonneg (by linarith) (Real.sqrt_nonneg _)) ?_
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg T)]
  exact (sq_expectHistory_le strat T [] _).trans
    (blackwell_expect_dist_sq_le hc hS hs₀ m hRnn hR strat adv hstep T hT)

/-- Finite-horizon pointwise-in-`T` Markov / Chebyshev tail probability bound
`Pr[dist(x̄_T, S) ≥ ε] ≤ (2 * R) ^ 2 / (T * ε ^ 2)` against deterministic adaptive adversaries with
deterministic payoffs. -/
theorem blackwell_prob_dist_ge_le {S : Set E} (hc : IsComplete S) (hS : Convex ℝ S)
    {s₀ : E} (hs₀ : s₀ ∈ S) (m : I → J → E) {R : ℝ} (hRnn : 0 ≤ R)
    (hR : ∀ i j, ‖m i j - s₀‖ ≤ R)
    (strat : ApproachStrategy I) (adv : List I → J)
    (hstep : ∀ (h : List I), 0 < h.length →
      let y := (h.length : ℝ)⁻¹ • sumPayoff m adv h
      let s := metricProjection S y
      ⟪y - s, expectedPayoff m (strat.prob h) (adv h) - s⟫ ≤ 0)
    (T : ℕ) (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    expectHistory strat T []
      (fun h => if ε ≤ distToSet S ((T : ℝ)⁻¹ • sumPayoff m adv h) then (1 : ℝ) else 0) ≤
      (2 * R) ^ 2 / ((T : ℝ) * ε ^ 2) := by
  simp_rw [← pow_le_pow_iff_left₀ hε.le (distToSet_nonneg S _) two_ne_zero]
  rw [← div_div]
  exact (expectHistory_indicator_le strat T [] _ (fun _ => sq_nonneg _) (pow_pos hε 2)).trans
    (div_le_div_of_nonneg_right
      (blackwell_expect_dist_sq_le hc hS hs₀ m hRnn hR strat adv hstep T hT) (sq_nonneg ε))

/-- A stationary feedback rule choosing mixed weights `prob y : I → ℝ` from the current running
average vector payoff `y : E`, independently of the adversary strategy. -/
structure FeedbackRule (I E : Type*) [Fintype I] where
  /-- Mixed action weights chosen given current running average vector payoff `y : E`. -/
  prob : E → I → ℝ
  /-- Every probability weight is nonnegative. -/
  nonneg : ∀ y i, 0 ≤ prob y i
  /-- Weights sum to `1` at every vector `y : E`. -/
  sum_eq_one : ∀ y, ∑ i, prob y i = 1

/-- Instantiate a feedback rule against a payoff matrix `m` and an adaptive adversary `adv`. -/
@[expose] noncomputable def FeedbackRule.toStrategy (rule : FeedbackRule I E)
    (m : I → J → E) (adv : List I → J) : ApproachStrategy I where
  prob h := rule.prob ((h.length : ℝ)⁻¹ • sumPayoff m adv h)
  nonneg _ i := rule.nonneg _ i
  sum_eq_one _ := rule.sum_eq_one _

/-- **Finite-horizon pointwise-in-`T` `L²`/`L¹`/Markov Blackwell approachability for convex sets**
(after [Blackwell1956]): for any nonempty complete convex set `S`, finite action game with
deterministic vector payoffs `m : I → J → E`, and `s₀ ∈ S` with `‖m i j - s₀‖ ≤ R`, if
`SatisfiesResponseCondition m S` holds, then there exists a single adversary-independent feedback
rule `rule : FeedbackRule I E` such that against *every* deterministic adaptive adversary
`adv : List I → J`, *every* fixed horizon `T ≥ 1`, and *every* `ε > 0`:
* `⟪y - s, m(rule.prob y, j) - s⟫ ≤ 0` for all `y : E`, `j : J` (`s = metricProjection S y`),
* `𝔼[dist(x̄_T, S) ^ 2] ≤ (2 * R) ^ 2 / T`,
* `𝔼[dist(x̄_T, S)] ≤ 2 * R / √T`, and
* `Pr[dist(x̄_T, S) ≥ ε] ≤ (2 * R) ^ 2 / (T * ε ^ 2)`.

Material deviations from [Blackwell1956]:
1. Establishes pointwise-in-`T` finite-horizon `L²`/`L¹`/Markov bounds rather than uniform
   almost-sure approachability `Pr[∃ t ≥ N₀, dist(x̄_t, S) ≥ ε] < ε`.
2. Uses deterministic adaptive adversaries `adv : List I → J` and deterministic vector payoffs
   `m : I → J → E` rather than randomized adversaries and random payoff distributions.
3. Obtains `rule` non-constructively via `Classical.choose` (not an explicit strategy). -/
theorem exists_approachStrategy_of_response [Fintype J] [Nonempty I]
    {S : Set E} (hc : IsComplete S) (hS : Convex ℝ S) {s₀ : E} (hs₀ : s₀ ∈ S)
    (m : I → J → E) {R : ℝ} (hRnn : 0 ≤ R) (hR : ∀ i j, ‖m i j - s₀‖ ≤ R)
    (hresp : SatisfiesResponseCondition m S) :
    ∃ rule : FeedbackRule I E,
      (∀ y j,
        let s := metricProjection S y
        ⟪y - s, expectedPayoff m (rule.prob y) j - s⟫ ≤ 0) ∧
      ∀ (adv : List I → J) (T : ℕ), 0 < T →
        expectHistory (rule.toStrategy m adv) T []
            (fun h => distToSet S ((T : ℝ)⁻¹ • sumPayoff m adv h) ^ 2) ≤
          (2 * R) ^ 2 / (T : ℝ) ∧
        expectHistory (rule.toStrategy m adv) T []
            (fun h => distToSet S ((T : ℝ)⁻¹ • sumPayoff m adv h)) ≤
          2 * R / Real.sqrt T ∧
        ∀ ε : ℝ, 0 < ε →
          expectHistory (rule.toStrategy m adv) T []
              (fun h => if ε ≤ distToSet S ((T : ℝ)⁻¹ • sumPayoff m adv h) then (1 : ℝ) else 0) ≤
            (2 * R) ^ 2 / ((T : ℝ) * ε ^ 2) := by
  classical
  choose prob hnn hsum hle using fun y : E =>
    halfspace_of_response hresp (y - metricProjection S y)
      ⟪y - metricProjection S y, metricProjection S y⟫ fun z hz => by
        linarith [inner_sub_right (𝕜 := ℝ) (y - metricProjection S y) z (metricProjection S y),
          inner_sub_metricProjection_le_zero hc hS y hz]
  let rule : FeedbackRule I E := ⟨prob, hnn, hsum⟩
  have hrule_step (y : E) (j : J) :
      ⟪y - metricProjection S y, expectedPayoff m (rule.prob y) j - metricProjection S y⟫ ≤ 0 := by
    rw [inner_sub_right]
    linarith [hle y j]
  exact ⟨rule, hrule_step, fun adv T hT =>
    let hs : ∀ h : List I, 0 < h.length → _ := fun h _ => hrule_step _ (adv h)
    ⟨blackwell_expect_dist_sq_le hc hS hs₀ m hRnn hR (rule.toStrategy m adv) adv hs T hT,
     blackwell_expect_dist_le hc hS hs₀ m hRnn hR (rule.toStrategy m adv) adv hs T hT,
     fun ε hε =>
       blackwell_prob_dist_ge_le hc hS hs₀ m hRnn hR (rule.toStrategy m adv) adv hs T hT hε⟩⟩

end AdaptiveRandomized

section JointNonapproachability

variable {I J E : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A causal adaptive randomized learner observing the reverse-ordered realized joint action
history `h : List (I × J)` (stored most-recent-first) and selecting mixed row weights on `I`. -/
structure JointStrategy (I J : Type*) [Fintype I] where
  /-- Mixed action weights `prob h : I → ℝ` played after observing joint history `h`. -/
  prob : List (I × J) → I → ℝ
  /-- Every probability weight is nonnegative. -/
  nonneg : ∀ h i, 0 ≤ prob h i
  /-- Weights sum to `1` at every joint history. -/
  sum_eq_one : ∀ h, ∑ i, prob h i = 1

omit [Fintype J] in
/-- Lift a row-history `ApproachStrategy I` to a `JointStrategy I J` by projecting joint histories
to realized row actions. -/
@[expose] def ApproachStrategy.toJointStrategy (strat : ApproachStrategy I) :
    JointStrategy I J where
  prob h := strat.prob (h.map Prod.fst)
  nonneg _ i := strat.nonneg _ i
  sum_eq_one _ := strat.sum_eq_one _

/-- Cumulative realized vector payoff along a reverse-ordered joint play history
`h : List (I × J)`. -/
@[expose] def sumJointPayoff (m : I → J → E) : List (I × J) → E
  | [] => 0
  | (i, j) :: rest => sumJointPayoff m rest + m i j

omit [Fintype I] [Fintype J] [InnerProductSpace ℝ E] in
@[simp] theorem sumJointPayoff_nil (m : I → J → E) : sumJointPayoff m [] = 0 := rfl

omit [Fintype I] [Fintype J] [InnerProductSpace ℝ E] in
@[simp] theorem sumJointPayoff_cons (m : I → J → E) (p : I × J) (h : List (I × J)) :
    sumJointPayoff m (p :: h) = sumJointPayoff m h + m p.1 p.2 := rfl

omit [Fintype J] [InnerProductSpace ℝ E] in
/-- Lift a stationary `FeedbackRule I E` to a causal `JointStrategy I J` selecting mixed row
weights from the current empirical average vector payoff `(h.length : ℝ)⁻¹ • sumJointPayoff m h`. -/
@[expose] noncomputable def FeedbackRule.toJointStrategy (rule : FeedbackRule I E)
    (m : I → J → E) : JointStrategy I J where
  prob h := rule.prob ((h.length : ℝ)⁻¹ • sumJointPayoff m h)
  nonneg _ i := rule.nonneg _ i
  sum_eq_one _ := rule.sum_eq_one _

/-- Exact `t`-round scalar expectation of `f : List (I × J) → ℝ` under joint randomized play of
`strat : JointStrategy I J` against a stationary mixed adversary `q : J → ℝ`, starting from prefix
history `h : List (I × J)` (stored most-recent-first). -/
@[expose] noncomputable def expectJointHistory (strat : JointStrategy I J) (q : J → ℝ) :
    ℕ → List (I × J) → (List (I × J) → ℝ) → ℝ
  | 0, h, f => f h
  | t + 1, h, f =>
      ∑ i : I, ∑ j : J, (strat.prob h i * q j) * expectJointHistory strat q t ((i, j) :: h) f

/-- Exact `t`-round vector expectation of `g : List (I × J) → E` under joint randomized play of
`strat : JointStrategy I J` against a stationary mixed adversary `q : J → ℝ`. -/
@[expose] noncomputable def expectJointHistoryVec (strat : JointStrategy I J) (q : J → ℝ) :
    ℕ → List (I × J) → (List (I × J) → E) → E
  | 0, h, g => g h
  | t + 1, h, g =>
      ∑ i : I, ∑ j : J, (strat.prob h i * q j) • expectJointHistoryVec strat q t ((i, j) :: h) g

private theorem sum_prob_mul_eq_one (strat : JointStrategy I J) {q : J → ℝ}
    (hq1 : ∑ j, q j = 1) (h : List (I × J)) :
    ∑ i : I, ∑ j : J, strat.prob h i * q j = 1 := by
  simp only [← mul_sum, hq1, mul_one, strat.sum_eq_one]

theorem expectJointHistory_const (strat : JointStrategy I J) {q : J → ℝ}
    (hq1 : ∑ j, q j = 1) (t : ℕ) (h : List (I × J)) (c : ℝ) :
    expectJointHistory strat q t h (fun _ => c) = c := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    simp only [expectJointHistory, ih, ← sum_mul, sum_prob_mul_eq_one strat hq1, one_mul]

private theorem expectJointHistory_sum {κ : Type*} (strat : JointStrategy I J) (q : J → ℝ)
    (t : ℕ) (h : List (I × J)) (s : Finset κ) (f : κ → List (I × J) → ℝ) :
    expectJointHistory strat q t h (fun x => ∑ k ∈ s, f k x) =
      ∑ k ∈ s, expectJointHistory strat q t h (f k) := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    simp only [expectJointHistory, ih, mul_sum]
    rw [eq_comm, Finset.sum_comm]
    exact sum_congr rfl fun i _ => Finset.sum_comm

theorem expectJointHistory_nonneg (strat : JointStrategy I J) {q : J → ℝ}
    (hq0 : ∀ j, 0 ≤ q j) (t : ℕ) (h : List (I × J))
    {f : List (I × J) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ expectJointHistory strat q t h f := by
  induction t generalizing h with
  | zero => exact hf h
  | succ t ih =>
    exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (strat.nonneg h i) (hq0 j)) (ih ((i, j) :: h))

private theorem expectJointHistoryVec_add (strat : JointStrategy I J) (q : J → ℝ)
    (t : ℕ) (h : List (I × J)) (f g : List (I × J) → E) :
    expectJointHistoryVec strat q t h (fun x => f x + g x) =
      expectJointHistoryVec strat q t h f + expectJointHistoryVec strat q t h g := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih => simp only [expectJointHistoryVec, ih, smul_add, sum_add_distrib]

private theorem expectJointHistoryVec_smul (strat : JointStrategy I J) (q : J → ℝ)
    (t : ℕ) (h : List (I × J)) (c : ℝ) (g : List (I × J) → E) :
    expectJointHistoryVec strat q t h (fun x => c • g x) =
      c • expectJointHistoryVec strat q t h g := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih => simp only [expectJointHistoryVec, ih, smul_sum, smul_comm _ c]

private theorem expectJointHistoryVec_smul_const (strat : JointStrategy I J) (q : J → ℝ)
    (t : ℕ) (h : List (I × J)) (f : List (I × J) → ℝ) (v : E) :
    expectJointHistoryVec strat q t h (fun x => f x • v) =
      expectJointHistory strat q t h f • v := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih => simp only [expectJointHistoryVec, expectJointHistory, ih, sum_smul, mul_smul]

private theorem expectJointHistoryVec_sum {κ : Type*} (strat : JointStrategy I J) (q : J → ℝ)
    (t : ℕ) (h : List (I × J)) (s : Finset κ) (g : κ → List (I × J) → E) :
    expectJointHistoryVec strat q t h (fun x => ∑ k ∈ s, g k x) =
      ∑ k ∈ s, expectJointHistoryVec strat q t h (g k) := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    simp only [expectJointHistoryVec, ih, smul_sum]
    rw [eq_comm, Finset.sum_comm]
    exact sum_congr rfl fun i _ => Finset.sum_comm

private theorem expectJointHistoryVec_succ_right (strat : JointStrategy I J) (q : J → ℝ)
    (t : ℕ) (h : List (I × J)) (g : List (I × J) → E) :
    expectJointHistoryVec strat q (t + 1) h g =
      expectJointHistoryVec strat q t h
        (fun x => ∑ i : I, ∑ j : J, (strat.prob x i * q j) • g ((i, j) :: x)) := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      congrArg ((strat.prob h i * q j) • ·) (ih ((i, j) :: h))

/-- Marginal row distribution `p_t(i) = 𝔼[strat.prob h_t i]` at round `t` starting from prefix `h`
under joint randomized play against stationary `q`. -/
@[expose] noncomputable def marginalProb (strat : JointStrategy I J) (q : J → ℝ)
    (t : ℕ) (h : List (I × J)) (i : I) : ℝ :=
  expectJointHistory strat q t h (fun x => strat.prob x i)

theorem marginalProb_nonneg (strat : JointStrategy I J) {q : J → ℝ}
    (hq0 : ∀ j, 0 ≤ q j) (t : ℕ) (h : List (I × J)) (i : I) :
    0 ≤ marginalProb strat q t h i :=
  expectJointHistory_nonneg strat hq0 t h fun x => strat.nonneg x i

theorem sum_marginalProb_eq_one (strat : JointStrategy I J) {q : J → ℝ}
    (hq1 : ∑ j, q j = 1) (t : ℕ) (h : List (I × J)) :
    ∑ i : I, marginalProb strat q t h i = 1 := by
  simp only [marginalProb, ← expectJointHistory_sum, strat.sum_eq_one,
    expectJointHistory_const strat hq1]

theorem expectJointHistoryVec_sumJointPayoff (m : I → J → E) (strat : JointStrategy I J)
    {q : J → ℝ} (hq1 : ∑ j, q j = 1) (T : ℕ) :
    expectJointHistoryVec strat q T [] (sumJointPayoff m) =
      ∑ t ∈ range T, bilinearPayoff m (marginalProb strat q t []) q := by
  induction T with
  | zero => simp [expectJointHistoryVec]
  | succ t ih =>
    rw [expectJointHistoryVec_succ_right, sum_range_succ, ← ih]
    have hstep (x : List (I × J)) :
        (∑ i : I, ∑ j : J, (strat.prob x i * q j) • sumJointPayoff m ((i, j) :: x)) =
          sumJointPayoff m x + bilinearPayoff m (strat.prob x) q := by
      simp only [sumJointPayoff_cons, smul_add, sum_add_distrib, ← sum_smul,
        sum_prob_mul_eq_one strat hq1, one_smul, bilinearPayoff]
    simp only [hstep, expectJointHistoryVec_add, bilinearPayoff_eq_sum_row,
      expectJointHistoryVec_sum, expectJointHistoryVec_smul_const, marginalProb]

/-- Jensen's inequality for `expectJointHistory`: for any convex function `φ : E → ℝ` on
`Set.univ`, `φ (𝔼[g]) ≤ 𝔼[φ ∘ g]`. -/
theorem convexOn_expectJointHistory_le {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (strat : JointStrategy I J) {q : J → ℝ} (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)
    (t : ℕ) (h : List (I × J)) (g : List (I × J) → E) :
    φ (expectJointHistoryVec strat q t h g) ≤
      expectJointHistory strat q t h (fun x => φ (g x)) := by
  induction t generalizing h with
  | zero => exact le_rfl
  | succ t ih =>
    simp only [expectJointHistoryVec, expectJointHistory, mul_smul, ← smul_sum]
    refine (hφ.map_sum_le (t := univ) (w := strat.prob h)
      (p := fun i => ∑ j : J, q j • expectJointHistoryVec strat q t ((i, j) :: h) g)
      (fun i _ => strat.nonneg h i) (strat.sum_eq_one h) fun _ _ => Set.mem_univ _).trans ?_
    refine sum_le_sum fun i _ => ?_
    simpa only [smul_eq_mul, mul_sum, mul_assoc] using mul_le_mul_of_nonneg_left
      ((hφ.map_sum_le (t := univ) (w := q)
        (p := fun j => expectJointHistoryVec strat q t ((i, j) :: h) g)
        (fun j _ => hq0 j) hq1 fun _ _ => Set.mem_univ _).trans
        (sum_le_sum fun j _ => by
          simpa only [smul_eq_mul] using mul_le_mul_of_nonneg_left (ih ((i, j) :: h)) (hq0 j)))
      (strat.nonneg h i)

/-- **Adaptive `L¹` finite-horizon necessity of Blackwell's condition** (after [Blackwell1956]):
if `¬ SatisfiesResponseCondition m S` for a nonempty complete convex set `S`, then there exist a
stationary mixed adversary strategy `q ∈ Δ(J)` and a gap `δ > 0` such that for *every* horizon
`T ≥ 1` and *every* causal adaptive randomized learner `strat : JointStrategy I J` observing the
full realized joint play history `List (I × J)` (including `rule.toJointStrategy m` for every
`rule : FeedbackRule I E` and `s.toJointStrategy` for every `s : ApproachStrategy I`),
`δ ≤ 𝔼[distToSet S ((T : ℝ)⁻¹ • sumJointPayoff m h)]`. -/
theorem exists_adaptive_nonapproachable_expect_dist_ge [Nonempty I] {m : I → J → E} {S : Set E}
    (hSne : S.Nonempty) (hSc : IsComplete S) (hScvx : Convex ℝ S)
    (hfail : ¬ SatisfiesResponseCondition m S) :
    ∃ (q : J → ℝ) (δ : ℝ),
      (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1 ∧ 0 < δ ∧
      ∀ (T : ℕ), 0 < T →
        ∀ (strat : JointStrategy I J),
          δ ≤ expectJointHistory strat q T []
            (fun h => distToSet S ((T : ℝ)⁻¹ • sumJointPayoff m h)) := by
  obtain ⟨q, δ, hq0, hq1, hδ, hopen⟩ := exists_nonapproachable_dist_ge hSne hSc hScvx hfail
  refine ⟨q, δ, hq0, hq1, hδ, fun T hT strat => ?_⟩
  have hmarg := hopen T hT (fun t => marginalProb strat q t [])
    fun t _ => ⟨marginalProb_nonneg strat hq0 t [], sum_marginalProb_eq_one strat hq1 t []⟩
  have hmean : expectJointHistoryVec strat q T []
      (fun h => (T : ℝ)⁻¹ • sumJointPayoff m h) =
      vecAvg (fun t => bilinearPayoff m (marginalProb strat q t []) q) T := by
    rw [expectJointHistoryVec_smul, expectJointHistoryVec_sumJointPayoff m strat hq1 T, vecAvg]
  exact (hmean ▸ hmarg).trans
    (convexOn_expectJointHistory_le (convexOn_univ_distToSet hSne hSc hScvx)
      strat hq0 hq1 T [] _)

end JointNonapproachability

end Cslib.MachineLearning.OnlineLearning.Blackwell
