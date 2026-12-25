/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.InnerProductSpace.MetricProjection
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Stochastic
import CslibFrontier.MachineLearning.OnlineLearning.Blackwell
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic expected internal regret, orthant projection, and regret-matching

This module formalizes **deterministic mixed-strategy (expected-regret, loss-convention)**
external, internal, and swap regret ([BlumMansour2007AGT] §4.2, §4.4, and Exercise 4.1), the
**Blackwell nonpositive-orthant potential bound** ([Blackwell1956]; [HartMasColell2000] §3,
Figure 2, pp. 1135-1138 and Appendix Step M1, p. 1146) built from the Euclidean projection
`nonposOrthant` / `metricProjection_nonposOrthant` imported from
`CslibFrontier.Foundations.Analysis.InnerProductSpace.MetricProjection` and the cone potential
bound `Blackwell.blackwell_cone_dist_sq_le_sum` imported from
`CslibFrontier.MachineLearning.OnlineLearning.Blackwell`, and the resulting horizon-free,
parameter-free **`O(√T)` deterministic expected regret-matching bounds**: the deterministic
halfspace/potential core after [HartMasColell2000] Theorem A (eqs. `(3.1)`-`(3.5)`, pp. 1133-1138)
and Theorem B (eqs. `(4.2a)`-`(4.2b)`, p. 1139).

## Scope

All regret functionals and learners in this module operate on **deterministic sequences of mixed
strategy vectors** `p : ℕ → ι → ℝ` and **loss vectors** `ℓ : ℕ → ι → ℝ` (the loss-minimization
convention of [BlumMansour2007AGT] §4.2, opposite in sign to the payoff convention of
[HartMasColell2000]). There is no `PMF`, `Measure`, pure-action sampling, realized-regret
feedback, or martingale / almost-sure convergence step here. In [HartMasColell2000] §3, Theorem A
establishes single-player almost-sure vanishing of realized regret under sampled pure play (with
its Corollary giving empirical correlated-equilibrium convergence); this module proves the
underlying deterministic finite-horizon expected-regret potential core, and companion
`CslibFrontier.GameTheory.Strategic.RegretMatching` derives the corresponding deterministic
product-mixed-distribution `ε`-CCE and `ε`-CE bounds.

1. **External, internal, and swap expected-regret functionals**: for a mixed-strategy sequence
   `p : ℕ → ι → ℝ` and loss sequence `ℓ : ℕ → ι → ℝ` over `T` rounds,
   `pairInternalRegret p ℓ T j k = ∑ t < T, p t j * (ℓ t j - ℓ t k)` weights each loss difference
   by the deterministic weight `p t j` (equaling `T * D_T^i(j, k)` in loss sign when each `p t` is
   a point mass on a realized pure action, and its conditional expectation given `p t` in general),
   `swapRegretOf p ℓ T δ` measures expected cost saved by a modification rule `δ : ι → ι`, and
   `externalRegretOf p ℓ T k` compares expected loss against the constant action `k`. Swap regret
   decomposes as `∑ j, pairInternalRegret p ℓ T j (δ j)`, bounding both internal regret
   (`δ = switchAction j k`) and external regret (`δ = fun _ => k`), while internal regret at most
   `R` bounds swap regret by `|ι| * R` ([BlumMansour2007AGT] Exercise 4.1).
2. **Euclidean projection onto `ℝ_{\le 0}^L` and Blackwell's potential**: reusing
   `Cslib.metricProjection`, `nonposOrthant`, and `metricProjection_nonposOrthant` from
   `CslibFrontier.Foundations.Analysis.InnerProductSpace.MetricProjection` together with
   `Blackwell.blackwell_cone_dist_sq_le_sum` from
   `CslibFrontier.MachineLearning.OnlineLearning.Blackwell`, the nearest point of
   `nonposOrthant L = {z : EuclideanSpace ℝ L | ∀ l, z l ≤ 0}` to `y` is `l ↦ min 0 (y l)`
   (Figure 2 of [HartMasColell2000], p. 1137), with squared residual norm `∑ l, max 0 (y l) ^ 2`.
   Whenever an instantaneous vector sequence `r : ℕ → L → ℝ` satisfies the **Blackwell halfspace
   condition** `∑ l, max 0 (∑ s < t, r s l) * r t l ≤ 0` for all `t < T`, the squared Euclidean
   distance of `∑ t < T, r t` to `nonposOrthant L` is at most `∑ t < T, ∑ l, r t l ^ 2`
   (`blackwell_orthant_potential_le`).
3. **Deterministic external regret-matching (`regretMatchingProb`)**: updating deterministically
   from cumulative expected external regrets via `p_t(a) ∝ [R_t(a)]_+` (and uniformly when no
   positive regrets exist; after [HartMasColell2000] eq. `(4.2b)`, p. 1139, in the
   [BlumMansour2007AGT] §4.2 expected-loss model) satisfies the Blackwell condition with equality
   in every round without any learning-rate or horizon parameter, yielding
   `externalRegretOf (regretMatchingProb ℓ) ℓ T k ≤ B √(|ι| T)` whenever pairwise loss differences
   are bounded by `B` (`regretMatching_externalRegret_le`).
4. **Deterministic stationary internal regret-matching (`internalRegretMatchingProb`)**: updating
   deterministically via a stationary distribution (`Matrix.stationaryVec`) of the
   positive-diagonal inertial transition matrix built from positive cumulative expected pairwise
   regrets (after [HartMasColell2000] eqs. `(2.2)` and `(3.1)`, pp. 1130-1138, in the
   [BlumMansour2007AGT] §4.2 expected-loss model) satisfies balance equation `(3.1)` and the
   Blackwell condition on `ι × ι` with equality, guaranteeing anytime expected internal regret at
   most `B √((|ι| - 1) T)` (`internalRegretMatching_pairInternalRegret_le`) and expected swap
   regret at most `B √(|ι| (|ι| - 1) T)` (`internalRegretMatching_swapRegret_le`).

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.Experts.switchAction`: the single-pair modification rule
  mapping `j` to `k` and fixing all other actions ([BlumMansour2007AGT] §4.4).
* `Cslib.MachineLearning.OnlineLearning.Experts.pairInternalRegret`,
  `Cslib.MachineLearning.OnlineLearning.Experts.swapRegretOf`,
  `Cslib.MachineLearning.OnlineLearning.Experts.externalRegretOf`: cumulative deterministic
  mixed-strategy (expected) internal, swap, and external regret over `T` rounds in loss convention.
* `Cslib.MachineLearning.OnlineLearning.Experts.regretMatchingStep`,
  `Cslib.MachineLearning.OnlineLearning.Experts.regretMatchingProb`: deterministic expected-regret
  external regret-matching learner (`p_t(a) ∝ [R_t(a)]_+`).
* `Cslib.MachineLearning.OnlineLearning.Experts.internalRegretTransition`,
  `Cslib.MachineLearning.OnlineLearning.Experts.internalRegretMatchingProb`: inertial
  regret-transition matrix and its deterministic expected-regret stationary internal
  regret-matching learner.

## Main results

* `Cslib.MachineLearning.OnlineLearning.Experts.swapRegretOf_eq_sum_pairInternalRegret`,
  `Cslib.MachineLearning.OnlineLearning.Experts.swapRegretOf_switchAction`,
  `Cslib.MachineLearning.OnlineLearning.Experts.swapRegretOf_const`,
  `Cslib.MachineLearning.OnlineLearning.Experts.swapRegretOf_le_card_mul_of_pairInternalRegret_le`:
  exact relationships among deterministic expected external, internal, and swap regret
  ([BlumMansour2007AGT] §4.2 and Exercise 4.1).
* `Cslib.MachineLearning.OnlineLearning.Experts.blackwell_orthant_potential_le`: Blackwell's
  quadratic potential bound for `ℝ_{\le 0}^L` ([HartMasColell2000] §3, Figure 2, and Step M1).
* `Cslib.MachineLearning.OnlineLearning.Experts.regretMatching_externalRegret_le`,
  `Cslib.MachineLearning.OnlineLearning.Experts.regretMatching_externalRegret_le_of_mem_Icc`,
  `Cslib.MachineLearning.OnlineLearning.Experts.regretMatching_externalRegret_le_of_abs_le`:
  anytime `O(√T)` deterministic expected external-regret bounds for `regretMatchingProb`
  (deterministic potential core after [HartMasColell2000] Theorem B; no action sampling or
  almost-sure convergence).
* `Cslib.MachineLearning.OnlineLearning.Experts.sum_mul_internalRegretTransition_balance`,
  `Cslib.MachineLearning.OnlineLearning.Experts.internalRegretMatching_pairInternalRegret_le`,
  `Cslib.MachineLearning.OnlineLearning.Experts.internalRegretMatching_swapRegret_le`:
  Hart-Mas-Colell balance equation `(3.1)` and anytime `O(√T)` deterministic expected internal-
  and swap-regret bounds (deterministic potential core after [HartMasColell2000] Theorem A; no
  pure-action sampling or martingale / almost-sure convergence).

## References

* [D. Blackwell, *An analog of the minimax theorem for vector payoffs*][Blackwell1956]
* [A. Blum and Y. Mansour, *Learning, Regret Minimization, and Equilibria*][BlumMansour2007AGT]
* [S. Hart and A. Mas-Colell, *A Simple Adaptive Procedure Leading to Correlated
  Equilibrium*][HartMasColell2000]
-/

public section

namespace Cslib.MachineLearning.OnlineLearning.Experts

open Finset Matrix Real Cslib
open scoped RealInnerProductSpace

/-! ### Internal, swap, and external regret functionals -/

section RegretDefs

variable {ι : Type*}

/-- The single-pair modification rule `switch_i(·, j, k)` of [BlumMansour2007AGT] (§4.4): replaces
action `j` by `k` and leaves every other action unchanged (`Function.update id j k`). -/
@[expose] def switchAction [DecidableEq ι] (j k : ι) : ι → ι :=
  Function.update id j k

@[simp] theorem switchAction_self [DecidableEq ι] (j k : ι) : switchAction j k j = k := by
  simp [switchAction]

theorem switchAction_of_ne [DecidableEq ι] {j k x : ι} (hx : x ≠ j) : switchAction j k x = x := by
  simp [switchAction, hx]

@[simp] theorem switchAction_same [DecidableEq ι] (j x : ι) : switchAction j j x = x := by
  by_cases h : x = j <;> simp [switchAction, h]

/-- Cumulative deterministic mixed-strategy (expected) **pairwise internal regret** for replacing
action `j` with `k` over the first `T` rounds in the loss convention ([BlumMansour2007AGT] §4.2).
This weights each loss difference `ℓ t j - ℓ t k` by `p t j`; it equals `T * D_T^i(j, k)` in
[HartMasColell2000] eq. `(2.1b)`, p. 1130 (with the payoff-to-loss sign flip) when each `p t` is a
point mass on a realized pure action, and equals its one-step conditional expectation given `p t`
in general. -/
@[expose] def pairInternalRegret (p ℓ : ℕ → ι → ℝ) (T : ℕ) (j k : ι) : ℝ :=
  ∑ t ∈ range T, p t j * (ℓ t j - ℓ t k)

@[simp] theorem pairInternalRegret_zero (p ℓ : ℕ → ι → ℝ) (j k : ι) :
    pairInternalRegret p ℓ 0 j k = 0 := by
  simp [pairInternalRegret]

@[simp] theorem pairInternalRegret_same (p ℓ : ℕ → ι → ℝ) (T : ℕ) (j : ι) :
    pairInternalRegret p ℓ T j j = 0 := by
  simp [pairInternalRegret]

theorem pairInternalRegret_succ (p ℓ : ℕ → ι → ℝ) (T : ℕ) (j k : ι) :
    pairInternalRegret p ℓ (T + 1) j k =
      pairInternalRegret p ℓ T j k + p T j * (ℓ T j - ℓ T k) :=
  sum_range_succ _ T

variable [Fintype ι]

/-- Cumulative deterministic mixed-strategy (expected) **swap regret** against a modification rule
`δ : ι → ι` over the first `T` rounds in the loss convention ([BlumMansour2007AGT] §4.2). -/
@[expose] def swapRegretOf (p ℓ : ℕ → ι → ℝ) (T : ℕ) (δ : ι → ι) : ℝ :=
  ∑ t ∈ range T, ∑ j, p t j * (ℓ t j - ℓ t (δ j))

/-- Cumulative deterministic mixed-strategy (expected) **external regret** against a fixed action
`k : ι` over the first `T` rounds in the loss convention ([BlumMansour2007AGT] §4.2). -/
@[expose] def externalRegretOf (p ℓ : ℕ → ι → ℝ) (T : ℕ) (k : ι) : ℝ :=
  ∑ t ∈ range T, (∑ j, p t j * ℓ t j - ℓ t k)

@[simp] theorem externalRegretOf_zero (p ℓ : ℕ → ι → ℝ) (k : ι) :
    externalRegretOf p ℓ 0 k = 0 := by
  simp [externalRegretOf]

theorem externalRegretOf_succ (p ℓ : ℕ → ι → ℝ) (T : ℕ) (k : ι) :
    externalRegretOf p ℓ (T + 1) k =
      externalRegretOf p ℓ T k + (∑ j, p T j * ℓ T j - ℓ T k) :=
  sum_range_succ _ T

/-- Swap regret against `δ` is the sum of the pairwise internal regrets `(j, δ j)` over all actions
`j` ([BlumMansour2007AGT] §4.2). -/
theorem swapRegretOf_eq_sum_pairInternalRegret (p ℓ : ℕ → ι → ℝ) (T : ℕ) (δ : ι → ι) :
    swapRegretOf p ℓ T δ = ∑ j, pairInternalRegret p ℓ T j (δ j) := by
  rw [swapRegretOf, sum_comm]
  rfl

@[simp] theorem swapRegretOf_id (p ℓ : ℕ → ι → ℝ) (T : ℕ) :
    swapRegretOf p ℓ T id = 0 := by
  simp [swapRegretOf]

/-- Swap regret against `switchAction j k` equals the pairwise internal regret `pairInternalRegret`
for `(j, k)` ([BlumMansour2007AGT] §§4.2, 4.4). -/
theorem swapRegretOf_switchAction [DecidableEq ι] (p ℓ : ℕ → ι → ℝ) (T : ℕ) (j k : ι) :
    swapRegretOf p ℓ T (switchAction j k) = pairInternalRegret p ℓ T j k := by
  rw [swapRegretOf_eq_sum_pairInternalRegret,
    Fintype.sum_eq_single j fun x hx => by rw [switchAction_of_ne hx, pairInternalRegret_same],
    switchAction_self]

/-- When `p t` sums to `1` in each round `t < T`, swap regret against the constant map `fun _ => k`
equals external regret against `k` ([BlumMansour2007AGT] §4.2). -/
theorem swapRegretOf_const {p ℓ : ℕ → ι → ℝ} {T : ℕ} (hp : ∀ t < T, ∑ j, p t j = 1) (k : ι) :
    swapRegretOf p ℓ T (fun _ => k) = externalRegretOf p ℓ T k :=
  sum_congr rfl fun t ht => by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp t (mem_range.mp ht), one_mul]

/-- **Exercise 4.1** of [BlumMansour2007AGT]: if every pairwise internal regret is at most `R`,
then swap regret against every modification rule `δ : ι → ι` is at most `|ι| * R`. -/
theorem swapRegretOf_le_card_mul_of_pairInternalRegret_le {p ℓ : ℕ → ι → ℝ} {T : ℕ} {R : ℝ}
    (hR : ∀ j k, pairInternalRegret p ℓ T j k ≤ R) (δ : ι → ι) :
    swapRegretOf p ℓ T δ ≤ Fintype.card ι * R := by
  rw [swapRegretOf_eq_sum_pairInternalRegret]
  exact (sum_le_sum fun j _ => hR j (δ j)).trans_eq (by simp [nsmul_eq_mul])

end RegretDefs

/-! ### Euclidean projection onto `ℝ_{\le 0}^L` and Blackwell's quadratic potential -/

section BlackwellPotential

variable {L : Type*} [Fintype L]

/-- **Blackwell's quadratic potential bound for the nonpositive orthant** ([Blackwell1956];
[HartMasColell2000] §3, pp. 1135–1138, and Appendix Step M1, p. 1146): if a sequence of vectors
`r : ℕ → L → ℝ` satisfies the halfspace condition
`∑ l, max 0 (∑ s ∈ range t, r s l) * r t l ≤ 0` at every round `t < T`, then
`∑ l, max 0 (∑ t ∈ range T, r t l) ^ 2 ≤ ∑ t ∈ range T, ∑ l, r t l ^ 2`.

Delegates directly to `Blackwell.blackwell_cone_dist_sq_le_sum` on `nonposOrthant L`. -/
theorem blackwell_orthant_potential_le {r : ℕ → L → ℝ} {T : ℕ}
    (hB : ∀ t < T, ∑ l, max 0 (∑ s ∈ range t, r s l) * r t l ≤ 0) :
    ∑ l, max 0 (∑ t ∈ range T, r t l) ^ 2 ≤ ∑ t ∈ range T, ∑ l, r t l ^ 2 := by
  have hsum (n : ℕ) : ∑ t ∈ range n, WithLp.toLp 2 (r t) =
      WithLp.toLp 2 (fun l => ∑ t ∈ range n, r t l) := PiLp.ext fun l => by simp
  have hcone := Blackwell.blackwell_cone_dist_sq_le_sum isComplete_nonposOrthant
    convex_nonposOrthant zero_mem_nonposOrthant (fun t => WithLp.toLp 2 (r t)) T fun t ht => by
      dsimp only
      rw [hsum t, sub_metricProjection_nonposOrthant, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct]
      simpa only [mul_comm (r t _)] using hB t ht
  rw [distToSet, hsum T, norm_sub_metricProjection_nonposOrthant_sq] at hcone
  simpa only [EuclideanSpace.real_norm_sq_eq] using hcone

/-- Coordinatewise consequence of `blackwell_orthant_potential_le`: every coordinate cumulative sum
is bounded by `√(∑ t < T, ∑ l, r t l ^ 2)`. -/
theorem blackwell_orthant_coord_le {r : ℕ → L → ℝ} {T : ℕ}
    (hB : ∀ t < T, ∑ l, max 0 (∑ s ∈ range t, r s l) * r t l ≤ 0) (l₀ : L) :
    ∑ t ∈ range T, r t l₀ ≤ √(∑ t ∈ range T, ∑ l, r t l ^ 2) :=
  (le_max_right 0 _).trans <| (sqrt_sq (le_max_left 0 _)).symm.trans_le <| sqrt_le_sqrt <|
    (single_le_sum (f := fun l => max 0 (∑ t ∈ range T, r t l) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ l₀)).trans (blackwell_orthant_potential_le hB)

end BlackwellPotential

/-! ### Blackwell's external regret-matching (`p_t(a) ∝ [R_t(a)]_+`) -/

section ExternalRegretMatching

variable {ι : Type*} [Fintype ι]

/-- One step of **Blackwell's external regret-matching** ([HartMasColell2000] eq. `(4.2b)`,
p. 1139): normalizes a nonnegative regret vector `rPos` when its sum is positive, and plays the
uniform distribution `1 / |ι|` otherwise. -/
@[expose] noncomputable def regretMatchingStep (rPos : ι → ℝ) (a : ι) : ℝ :=
  if ∑ b, rPos b = 0 then 1 / Fintype.card ι else rPos a / ∑ b, rPos b

theorem regretMatchingStep_nonneg {rPos : ι → ℝ} (hr : ∀ b, 0 ≤ rPos b) (a : ι) :
    0 ≤ regretMatchingStep rPos a := by
  unfold regretMatchingStep
  split_ifs with h0
  · positivity
  · exact div_nonneg (hr a) (sum_nonneg fun b _ => hr b)

theorem sum_regretMatchingStep [Nonempty ι] {rPos : ι → ℝ} :
    ∑ a, regretMatchingStep rPos a = 1 := by
  unfold regretMatchingStep
  split_ifs with h0
  · simp only [sum_const, card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · rw [← sum_div, div_self h0]

/-- Key proportionality identity of `regretMatchingStep`: for any nonnegative `rPos`,
`rPos a = (∑ b, rPos b) * regretMatchingStep rPos a` holds unconditionally (without splitting on
whether `∑ b, rPos b = 0`). -/
theorem mul_regretMatchingStep_eq {rPos : ι → ℝ} (hr : ∀ b, 0 ≤ rPos b) (a : ι) :
    (∑ b, rPos b) * regretMatchingStep rPos a = rPos a := by
  unfold regretMatchingStep
  split_ifs with h0
  · rw [h0, zero_mul]
    exact ((sum_eq_zero_iff_of_nonneg fun b _ => hr b).mp h0 a (mem_univ a)).symm
  · exact mul_div_cancel₀ (rPos a) h0

/-- **Deterministic mixed-strategy external regret-matching learner** (expected-regret,
loss-convention form after [Blackwell1956], [HartMasColell2000] §4(c), eqs. `(4.2a)`-`(4.2b)`,
p. 1139, and [BlumMansour2007AGT] §4.2): in round `t`, updates deterministically from cumulative
expected external regrets `max 0 (externalRegretOf p ℓ t a)` (defaulting to the uniform
distribution when no action has positive regret), without pure-action sampling or realized-regret
feedback. -/
noncomputable def regretMatchingProb (ℓ : ℕ → ι → ℝ) : ℕ → ι → ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf fun t p =>
    regretMatchingStep fun a =>
      max 0 (∑ s : Fin t, (∑ b, p s.val s.isLt b * ℓ s.val b - ℓ s.val a))

/-- Unfolding equation for `regretMatchingProb`: round `t` applies `regretMatchingStep` to the
positive cumulative external regrets from rounds `< t`. -/
theorem regretMatchingProb_eq (ℓ : ℕ → ι → ℝ) (t : ℕ) :
    regretMatchingProb ℓ t =
      regretMatchingStep fun a => max 0 (externalRegretOf (regretMatchingProb ℓ) ℓ t a) := by
  conv_lhs => rw [regretMatchingProb, WellFounded.fix_eq]
  refine congrArg regretMatchingStep (funext fun a => congrArg (max 0) ?_)
  rw [externalRegretOf, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- In round `0`, `regretMatchingProb` plays the uniform distribution `1 / |ι|`. -/
@[simp] theorem regretMatchingProb_zero (ℓ : ℕ → ι → ℝ) (a : ι) :
    regretMatchingProb ℓ 0 a = 1 / Fintype.card ι := by
  rw [regretMatchingProb_eq]
  simp [regretMatchingStep]

/-- `regretMatchingProb` is causal (an online algorithm): round `t` depends only on losses before
round `t`. -/
theorem regretMatchingProb_congr {ℓ ℓ' : ℕ → ι → ℝ} {t : ℕ} (h : ∀ s < t, ℓ s = ℓ' s) :
    regretMatchingProb ℓ t = regretMatchingProb ℓ' t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rw [regretMatchingProb_eq, regretMatchingProb_eq]
    exact congrArg regretMatchingStep <| funext fun a => congrArg (max 0) <|
      sum_congr rfl fun s hs => by
        rw [ih s (mem_range.mp hs) fun u hu => h u (hu.trans (mem_range.mp hs)),
          h s (mem_range.mp hs)]

theorem regretMatchingProb_nonneg (ℓ : ℕ → ι → ℝ) (t : ℕ) (a : ι) :
    0 ≤ regretMatchingProb ℓ t a := by
  rw [regretMatchingProb_eq]
  exact regretMatchingStep_nonneg (fun _ => le_max_left _ _) a

theorem sum_regretMatchingProb [Nonempty ι] (ℓ : ℕ → ι → ℝ) (t : ℕ) :
    ∑ a, regretMatchingProb ℓ t a = 1 := by
  rw [regretMatchingProb_eq]
  exact sum_regretMatchingStep

/-- `regretMatchingProb` satisfies the **Blackwell halfspace condition with equality** in every
round `t`, for arbitrary real-valued losses. -/
theorem sum_max_externalRegret_mul_sub_eq_zero [Nonempty ι] (ℓ : ℕ → ι → ℝ) (t : ℕ) :
    ∑ a, max 0 (externalRegretOf (regretMatchingProb ℓ) ℓ t a) *
        (∑ b, regretMatchingProb ℓ t b * ℓ t b - ℓ t a) = 0 := by
  rw [sum_congr rfl fun a _ => congrArg (· * _)
    (regretMatchingProb_eq ℓ t ▸ (mul_regretMatchingStep_eq (fun _ => le_max_left _ _) a).symm)]
  simp only [mul_assoc, ← mul_sum, mul_sub, sum_sub_distrib, ← sum_mul,
    sum_regretMatchingProb, one_mul, sub_self]

/-- Quadratic potential bound for `regretMatchingProb`: the sum of squared positive external regrets
after `T` rounds is at most `∑ t < T, ∑ a, (⟨p_t, ℓ_t⟩ - ℓ_t(a)) ^ 2`. -/
theorem sum_max_externalRegret_regretMatchingProb_sq_le [Nonempty ι] (ℓ : ℕ → ι → ℝ) (T : ℕ) :
    ∑ a, max 0 (externalRegretOf (regretMatchingProb ℓ) ℓ T a) ^ 2 ≤
      ∑ t ∈ range T, ∑ a, (∑ b, regretMatchingProb ℓ t b * ℓ t b - ℓ t a) ^ 2 :=
  blackwell_orthant_potential_le (r := fun t a => ∑ b, regretMatchingProb ℓ t b * ℓ t b - ℓ t a)
    fun t _ => (sum_max_externalRegret_mul_sub_eq_zero ℓ t).le

/-- **Anytime `O(√T)` deterministic expected external-regret bound for `regretMatchingProb`**
(deterministic finite-horizon halfspace/potential core after [Blackwell1956] and
[HartMasColell2000] §4(c), Theorem B, p. 1139, in the expected-loss convention of
[BlumMansour2007AGT] §4.2, without pure-action sampling, realized-regret feedback, or martingale /
almost-sure convergence): if pairwise loss differences in rounds `< T` are bounded by `B ≥ 0`, then
against every expert `k : ι`,
`externalRegretOf (regretMatchingProb ℓ) ℓ T k ≤ B * √(|ι| * T)`. -/
theorem regretMatching_externalRegret_le {ℓ : ℕ → ι → ℝ} {T : ℕ} {B : ℝ} (hB0 : 0 ≤ B)
    (hℓ : ∀ s < T, ∀ a b, |ℓ s a - ℓ s b| ≤ B) (k : ι) :
    externalRegretOf (regretMatchingProb ℓ) ℓ T k ≤ B * √(Fintype.card ι * T) := by
  have : Nonempty ι := ⟨k⟩
  refine (blackwell_orthant_coord_le
    (fun t _ => (sum_max_externalRegret_mul_sub_eq_zero ℓ t).le) k).trans <|
    (sqrt_le_sqrt <| (sum_le_sum (g := fun _ => (Fintype.card ι : ℝ) * B ^ 2) fun t ht =>
      (sum_le_sum (g := fun _ => B ^ 2) fun a _ => (sq_abs _).symm.trans_le <|
        pow_le_pow_left₀ (abs_nonneg _) (by
          rw [show ∑ b, regretMatchingProb ℓ t b * ℓ t b - ℓ t a =
              ∑ b, regretMatchingProb ℓ t b * (ℓ t b - ℓ t a) by
            simp [mul_sub, sum_sub_distrib, ← sum_mul, sum_regretMatchingProb]]
          exact (abs_sum_le_sum_abs _ _).trans <|
            (sum_le_sum (g := fun b => regretMatchingProb ℓ t b * B) fun b _ => by
              rw [abs_mul, abs_of_nonneg (regretMatchingProb_nonneg ℓ t b)]
              exact mul_le_mul_of_nonneg_left (hℓ t (mem_range.mp ht) b a)
                (regretMatchingProb_nonneg ℓ t b)).trans_eq
              (by rw [← sum_mul, sum_regretMatchingProb, one_mul])) 2).trans_eq
        (by simp [nsmul_eq_mul])).trans_eq (by
          simp only [sum_const, card_range, nsmul_eq_mul]
          ring : _ = B ^ 2 * ((Fintype.card ι : ℝ) * T))).trans_eq
      (by rw [sqrt_mul (sq_nonneg B), sqrt_sq hB0])

/-- Specialization of `regretMatching_externalRegret_le` to `[0, 1]`-valued losses
([BlumMansour2007AGT] §4.2 convention): external regret at most `√(|ι| * T)` for all `T`. -/
theorem regretMatching_externalRegret_le_of_mem_Icc {ℓ : ℕ → ι → ℝ} {T : ℕ}
    (hℓ : ∀ s < T, ∀ a, ℓ s a ∈ Set.Icc (0 : ℝ) 1) (k : ι) :
    externalRegretOf (regretMatchingProb ℓ) ℓ T k ≤ √(Fintype.card ι * T) := by
  simpa only [one_mul] using regretMatching_externalRegret_le zero_le_one (fun s hs a b =>
    abs_le.mpr ⟨by linarith [(hℓ s hs a).1, (hℓ s hs b).2],
      by linarith [(hℓ s hs a).2, (hℓ s hs b).1]⟩) k

/-- Specialization of `regretMatching_externalRegret_le` to `[-M, M]`-valued losses: external regret
at most `2 * M * √(|ι| * T)` for all `T`. -/
theorem regretMatching_externalRegret_le_of_abs_le {ℓ : ℕ → ι → ℝ} {T : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hℓ : ∀ s < T, ∀ a, |ℓ s a| ≤ M) (k : ι) :
    externalRegretOf (regretMatchingProb ℓ) ℓ T k ≤ 2 * M * √(Fintype.card ι * T) :=
  regretMatching_externalRegret_le (by positivity) (fun s hs a b =>
    (abs_sub _ _).trans (by linarith [hℓ s hs a, hℓ s hs b])) k

end ExternalRegretMatching

/-! ### Deterministic stationary internal regret-matching (after Hart-Mas-Colell Theorem A) -/

section InternalRegretMatching

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Inertial regret-transition matrix** of [HartMasColell2000] (§2, eq. `(2.2)`, p. 1130, and
Appendix p. 1144) with positive normalization `μ = 1 + ∑ j', ∑ k', rPos j' k'`: off-diagonal entry
`(j, k)` is `rPos j k / μ`, and diagonal entry `(j, j)` carries the remaining positive inertia mass
`1 - (∑ k' ≠ j, rPos j k') / μ`. -/
noncomputable def internalRegretTransition (rPos : ι → ι → ℝ) : Matrix ι ι ℝ :=
  let μ := 1 + ∑ j', ∑ k', rPos j' k'
  Matrix.of fun j k =>
    if k = j then 1 - (∑ k' ∈ univ.erase j, rPos j k') / μ
    else rPos j k / μ

theorem internalRegretTransition_mem_rowStochastic {rPos : ι → ι → ℝ}
    (hr : ∀ j k, 0 ≤ rPos j k) :
    internalRegretTransition rPos ∈ rowStochastic ℝ ι := by
  set μ : ℝ := 1 + ∑ j', ∑ k', rPos j' k' with hμ
  have hμ_pos : 0 < μ :=
    add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun j' _ => sum_nonneg fun k' _ => hr j' k')
  refine mem_rowStochastic_iff_sum.mpr ⟨fun j k => by
      dsimp only [internalRegretTransition, of_apply]
      rw [← hμ]
      split_ifs
      · linarith [(div_le_one hμ_pos (a := ∑ k' ∈ univ.erase j, rPos j k')).mpr <| by
          linarith [(sum_le_univ_sum_of_nonneg (s := univ.erase j) (hr j)).trans
            (single_le_sum (fun j' _ => sum_nonneg fun k' _ => hr j' k') (mem_univ j)), hμ]]
      · exact div_nonneg (hr j k) hμ_pos.le, fun j => by
      dsimp only [internalRegretTransition, of_apply]
      rw [← add_sum_erase _ _ (mem_univ j), ite_eq_left rfl,
        sum_congr rfl fun x hx => ite_eq_right (ne_of_mem_erase hx), ← sum_div]
      ring⟩

/-- **Balance equation `(3.1)`** of [HartMasColell2000] (§3, p. 1133, and `(3.5)` on p. 1137):
any stationary vector `q` of `internalRegretTransition rPos` (where `rPos ≥ 0` and `rPos j j = 0`)
satisfies `∑ k, q k * rPos k j = q j * ∑ k, rPos j k` for every action `j`. -/
theorem sum_mul_internalRegretTransition_balance {rPos : ι → ι → ℝ} {q : ι → ℝ}
    (hr : ∀ j k, 0 ≤ rPos j k) (hdiag : ∀ j, rPos j j = 0)
    (hstat : q ᵥ* internalRegretTransition rPos = q) (j : ι) :
    ∑ k, q k * rPos k j = q j * ∑ k, rPos j k := by
  set μ : ℝ := 1 + ∑ j', ∑ k', rPos j' k' with hμ
  have hμ_pos : 0 < μ :=
    add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun j' _ => sum_nonneg fun k' _ => hr j' k')
  have hj := congrArg (μ * ·) (congrFun hstat j)
  rw [vecMul_apply_eq_sum, ← add_sum_erase _ _ (mem_univ j),
    (sum_congr rfl (g := fun k => q k * rPos k j / μ) fun k hk => by
      simp only [internalRegretTransition, of_apply, ite_eq_right (ne_of_mem_erase hk).symm,
        ← hμ, mul_div_assoc]).trans (sum_div ..).symm] at hj
  dsimp only [internalRegretTransition, of_apply] at hj
  rw [← hμ, ite_eq_left rfl] at hj
  field_simp [hμ_pos.ne'] at hj
  rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase univ (fun k => rPos j k) (mem_univ j),
    hdiag j]
  linarith

omit [DecidableEq ι] in
/-- **Equations `(3.3)`–`(3.4)`** of [HartMasColell2000] (§3, pp. 1136–1137): whenever `q` satisfies
the balance equation `(3.1)` for `rPos`, the inner product of `rPos` with the instantaneous
pairwise regret vector `(j, k) ↦ q j * (v j - v k)` vanishes identically for every loss/payoff
vector `v : ι → ℝ`. -/
theorem sum_balance_mul_sub_eq_zero {rPos : ι → ι → ℝ} {q : ι → ℝ}
    (hbal : ∀ j, ∑ k, q k * rPos k j = q j * ∑ k, rPos j k) (v : ι → ℝ) :
    ∑ p : ι × ι, rPos p.1 p.2 * (q p.1 * (v p.1 - v p.2)) = 0 := by
  rw [Fintype.sum_prod_type,
    sum_congr rfl (g := fun j => v j * (q j * ∑ k, rPos j k) - ∑ k, v k * (q j * rPos j k))
      fun j _ => by
        simp only [show ∀ k, rPos j k * (q j * (v j - v k)) =
            v j * (q j * rPos j k) - v k * (q j * rPos j k) from fun _ => by ring,
          sum_sub_distrib, ← mul_sum],
    sum_sub_distrib, sum_comm (f := fun j k => v k * (q j * rPos j k)),
    sum_congr rfl (f := fun k => ∑ j, v k * (q j * rPos j k)) fun k _ => by
      rw [← mul_sum, hbal k],
    sub_self]

/-- **Deterministic mixed-strategy stationary internal regret-matching learner** (expected-regret,
loss-convention form after [HartMasColell2000] §3, eq. `(3.1)`, p. 1133, and [BlumMansour2007AGT]
§4.2): in round `t`, chooses `Matrix.stationaryVec` of the inertial regret-transition matrix formed
deterministically from the positive cumulative expected pairwise internal regrets of rounds `< t`,
without pure-action sampling or realized-regret feedback. -/
noncomputable def internalRegretMatchingProb (ℓ : ℕ → ι → ℝ) : ℕ → ι → ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf fun t p =>
    Matrix.stationaryVec (internalRegretTransition fun j k =>
      max 0 (∑ s : Fin t, p s.val s.isLt j * (ℓ s.val j - ℓ s.val k)))

/-- Unfolding equation for `internalRegretMatchingProb`. -/
theorem internalRegretMatchingProb_eq (ℓ : ℕ → ι → ℝ) (t : ℕ) :
    internalRegretMatchingProb ℓ t =
      Matrix.stationaryVec (internalRegretTransition fun j k =>
        max 0 (pairInternalRegret (internalRegretMatchingProb ℓ) ℓ t j k)) := by
  conv_lhs => rw [internalRegretMatchingProb, WellFounded.fix_eq]
  refine congrArg (fun M => Matrix.stationaryVec (internalRegretTransition M)) <|
    funext fun j => funext fun k => congrArg (max 0) ?_
  rw [pairInternalRegret, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- `internalRegretMatchingProb` is causal (an online algorithm): round `t` depends only on losses
before round `t`. -/
theorem internalRegretMatchingProb_congr {ℓ ℓ' : ℕ → ι → ℝ} {t : ℕ}
    (h : ∀ s < t, ℓ s = ℓ' s) :
    internalRegretMatchingProb ℓ t = internalRegretMatchingProb ℓ' t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rw [internalRegretMatchingProb_eq, internalRegretMatchingProb_eq]
    exact congrArg (fun M => Matrix.stationaryVec (internalRegretTransition M)) <|
      funext fun j => funext fun k => congrArg (max 0) <| sum_congr rfl fun s hs => by
        rw [ih s (mem_range.mp hs) fun u hu => h u (hu.trans (mem_range.mp hs)),
          h s (mem_range.mp hs)]

theorem internalRegretMatchingProb_nonneg [Nonempty ι] (ℓ : ℕ → ι → ℝ) (t : ℕ) (a : ι) :
    0 ≤ internalRegretMatchingProb ℓ t a := by
  rw [internalRegretMatchingProb_eq]
  exact stationaryVec_nonneg (internalRegretTransition_mem_rowStochastic fun _ _ => le_max_left _ _)
    a

theorem sum_internalRegretMatchingProb [Nonempty ι] (ℓ : ℕ → ι → ℝ) (t : ℕ) :
    ∑ a, internalRegretMatchingProb ℓ t a = 1 := by
  rw [internalRegretMatchingProb_eq]
  exact sum_stationaryVec (internalRegretTransition_mem_rowStochastic fun _ _ => le_max_left _ _)

theorem internalRegretMatchingProb_le_one [Nonempty ι] (ℓ : ℕ → ι → ℝ) (t : ℕ) (a : ι) :
    internalRegretMatchingProb ℓ t a ≤ 1 :=
  (single_le_sum (fun b _ => internalRegretMatchingProb_nonneg ℓ t b) (mem_univ a)).trans_eq
    (sum_internalRegretMatchingProb ℓ t)

/-- `internalRegretMatchingProb` satisfies Hart and Mas-Colell's balance equation `(3.1)` in every
round `t`. -/
theorem sum_mul_posPairInternalRegret_eq [Nonempty ι] (ℓ : ℕ → ι → ℝ) (t : ℕ) (j : ι) :
    ∑ k, internalRegretMatchingProb ℓ t k *
        max 0 (pairInternalRegret (internalRegretMatchingProb ℓ) ℓ t k j) =
      internalRegretMatchingProb ℓ t j *
        ∑ k, max 0 (pairInternalRegret (internalRegretMatchingProb ℓ) ℓ t j k) :=
  sum_mul_internalRegretTransition_balance (fun _ _ => le_max_left _ _)
    (fun _ => by rw [pairInternalRegret_same, max_self])
    (internalRegretMatchingProb_eq ℓ t ▸
      stationaryVec_vecMul
        (internalRegretTransition_mem_rowStochastic fun _ _ => le_max_left _ _)) j

/-- Quadratic potential bound for `internalRegretMatchingProb`: when pairwise loss differences in
rounds `< T` are bounded by `B`,
`∑ p : ι × ι, max 0 (pairInternalRegret (internalRegretMatchingProb ℓ) ℓ T p.1 p.2) ^ 2 ≤
B ^ 2 * ((|ι| - 1 : ℕ) * T)`. -/
theorem sum_max_pairInternalRegret_sq_le [Nonempty ι] {ℓ : ℕ → ι → ℝ} {T : ℕ} {B : ℝ}
    (hℓ : ∀ s < T, ∀ a b, |ℓ s a - ℓ s b| ≤ B) :
    ∑ p : ι × ι,
        max 0 (pairInternalRegret (internalRegretMatchingProb ℓ) ℓ T p.1 p.2) ^ 2 ≤
      B ^ 2 * ((Fintype.card ι - 1 : ℕ) * T) := by
  set q := internalRegretMatchingProb ℓ
  refine (blackwell_orthant_potential_le
    (L := ι × ι) (r := fun t p => q t p.1 * (ℓ t p.1 - ℓ t p.2)) (T := T) fun t _ =>
      (sum_balance_mul_sub_eq_zero (sum_mul_posPairInternalRegret_eq ℓ t) (ℓ t)).le).trans <|
    (sum_le_sum (g := fun _ => B ^ 2 * (Fintype.card ι - 1 : ℕ)) fun t ht => by
      rw [Fintype.sum_prod_type]
      refine (sum_le_sum fun j _ => ?_).trans_eq
        (by rw [← sum_mul, sum_internalRegretMatchingProb ℓ t, one_mul])
      rw [← add_sum_erase _ _ (mem_univ j), sub_self, mul_zero, zero_pow two_ne_zero, zero_add]
      refine (sum_le_sum (g := fun _ => q t j * B ^ 2) fun k _ => by
        rw [mul_pow, ← sq_abs (ℓ t j - ℓ t k)]
        exact (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (hℓ t (mem_range.mp ht) j k) 2) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (by nlinarith [internalRegretMatchingProb_nonneg ℓ t j,
            internalRegretMatchingProb_le_one ℓ t j]) (sq_nonneg B))).trans_eq (by
            simp only [sum_const, card_erase_of_mem (mem_univ j), card_univ, nsmul_eq_mul]
            ring)).trans_eq (by
      simp only [sum_const, card_range, nsmul_eq_mul]
      ring)

/-- **Anytime `O(√T)` deterministic expected internal-regret bound for
`internalRegretMatchingProb`** (deterministic finite-horizon halfspace/potential core after
[HartMasColell2000] §3, Theorem A, pp. 1133, 1138, in the expected-loss convention of
[BlumMansour2007AGT] §4.2, without pure-action sampling, realized-regret feedback, or martingale /
almost-sure convergence): if pairwise loss differences in rounds `< T` are bounded by `B ≥ 0`, then
`internalRegretMatchingProb` achieves expected pairwise internal regret at most
`B * √((|ι| - 1) * T)` for every pair of actions `(j, k)` and every horizon `T`. -/
theorem internalRegretMatching_pairInternalRegret_le {ℓ : ℕ → ι → ℝ} {T : ℕ} {B : ℝ}
    (hB0 : 0 ≤ B) (hℓ : ∀ s < T, ∀ a b, |ℓ s a - ℓ s b| ≤ B) (j k : ι) :
    pairInternalRegret (internalRegretMatchingProb ℓ) ℓ T j k ≤
      B * √((Fintype.card ι - 1 : ℕ) * T) := by
  have : Nonempty ι := ⟨j⟩
  refine (le_max_right 0 _).trans <| (sqrt_sq (le_max_left 0 _)).symm.trans_le <|
    (sqrt_le_sqrt ((single_le_sum (f := fun p : ι × ι =>
      max 0 (pairInternalRegret (internalRegretMatchingProb ℓ) ℓ T p.1 p.2) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ (j, k))).trans
      (sum_max_pairInternalRegret_sq_le hℓ))).trans_eq ?_
  rw [sqrt_mul (sq_nonneg B), sqrt_sq hB0]

/-- **Anytime `O(√T)` deterministic expected swap-regret bound for `internalRegretMatchingProb`**:
by Cauchy-Schwarz over the `|ι|` pairs `(j, δ j)`, if pairwise loss differences in rounds `< T` are
bounded by `B ≥ 0`, then against every modification rule `δ : ι → ι`,
`swapRegretOf (internalRegretMatchingProb ℓ) ℓ T δ ≤ B * √(|ι| * (|ι| - 1) * T)`. -/
theorem internalRegretMatching_swapRegret_le [Nonempty ι] {ℓ : ℕ → ι → ℝ} {T : ℕ} {B : ℝ}
    (hB0 : 0 ≤ B) (hℓ : ∀ s < T, ∀ a b, |ℓ s a - ℓ s b| ≤ B) (δ : ι → ι) :
    swapRegretOf (internalRegretMatchingProb ℓ) ℓ T δ ≤
      B * √(Fintype.card ι * (Fintype.card ι - 1 : ℕ) * T) := by
  set rPos : ι → ℝ := fun j =>
    max 0 (pairInternalRegret (internalRegretMatchingProb ℓ) ℓ T j (δ j))
  have hsub_sq : ∑ j, rPos j ^ 2 ≤ B ^ 2 * ((Fintype.card ι - 1 : ℕ) * T) :=
    (sum_map univ ⟨fun j => (j, δ j), fun _ _ h => (Prod.mk.inj h).1⟩ fun p =>
      max 0 (pairInternalRegret (internalRegretMatchingProb ℓ) ℓ T p.1 p.2) ^ 2).symm.trans_le <|
      (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans (sum_max_pairInternalRegret_sq_le hℓ)
  rw [swapRegretOf_eq_sum_pairInternalRegret]
  exact (sum_le_sum fun j _ => le_max_right 0 _).trans <|
    (sqrt_sq (sum_nonneg fun _ _ => le_max_left 0 _)).symm.trans_le <|
    (sqrt_le_sqrt (((by simpa only [card_univ] using
      _root_.sq_sum_le_card_mul_sum_sq (s := univ) (f := rPos) :
        (∑ j, rPos j) ^ 2 ≤ Fintype.card ι * ∑ j, rPos j ^ 2).trans
      (mul_le_mul_of_nonneg_left hsub_sq (Nat.cast_nonneg _))).trans_eq
        (show _ = B ^ 2 * (Fintype.card ι * (Fintype.card ι - 1 : ℕ) * T) by ring))).trans_eq
      (by rw [sqrt_mul (sq_nonneg B), sqrt_sq hB0])

end InternalRegretMatching

end Cslib.MachineLearning.OnlineLearning.Experts
