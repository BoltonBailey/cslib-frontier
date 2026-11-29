/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
public import CslibFrontier.Foundations.Analysis.Convex.Strong
public import CslibFrontier.Foundations.Analysis.InnerProductSpace.MetricProjection
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.Compact
import CslibFrontier.MachineLearning.OnlineLearning.OnlineGradientDescent
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Follow the regularized leader

In online convex optimization a learner plays a point `x t` of a set `K` and then suffers the loss
`ℓ t (x t)`. *Follow the regularized leader* (FTRL) [Orabona2019, Algorithm 7.1]
[Hazan2022, Algorithm 13] plays a minimizer over `K` of a regularizer plus the losses seen so far:

* **Constant regularizer** (`IsFTRL K ψ ℓ x`):
  `x t ∈ argmin_{y ∈ K} ftrlObjective ψ ℓ t y`, `ftrlObjective ψ ℓ t y = ψ y + ∑ s < t, ℓ s y`.
* **Time-varying regularizers** (`IsTimeVaryingFTRL K ψ ℓ x`, for `ψ : ℕ → E → ℝ`):
  `x t ∈ argmin_{y ∈ K} timeVaryingFtrlObjective ψ ℓ t y`,
  `timeVaryingFtrlObjective ψ ℓ t y = ψ t y + ∑ s < t, ℓ s y`.

Rounds are indexed from `0`, so `x t`, `ℓ t` and `ψ t` are the source's `x_{t+1}`, `ℓ_{t+1}` and
`ψ_{t+1}`. Minimizers need not be unique, so `IsFTRL` and `IsTimeVaryingFTRL` describe families of
runs. They exist when `K` is compact and nonempty and the regularizers and losses are continuous on
`K` (`exists_isFTRL`, `exists_isTimeVaryingFTRL`), and the run is unique under positive strong
convexity (`IsFTRL.unique`, `IsTimeVaryingFTRL.unique`). Both predicates constrain the realized
sequence pointwise, and `x t` depends only on `ℓ 0, …, ℓ (t - 1)`, so every bound below also holds
when an adaptive adversary chooses `ℓ t` after seeing `x 0, …, x t`. `lazyOGD` constructs such a
run explicitly for adaptively chosen gradients.

The analysis follows [Orabona2019, §7]. The regret equalities `timeVaryingFtrl_regret_eq` and
`ftrl_regret_eq` [Orabona2019, Lemma 7.1] hold for every sequence. With the minimality of `x T`
they give the "be the leader" / stability bounds `IsFTRL.regret_le_add_sum_sub`
[Hazan2022, Lemma 5.3] and `IsTimeVaryingFTRL.regret_le_add_sum_sub` (plus its specialization
`IsTimeVaryingFTRL.regret_le_add_sum_sub_of_mono` for non-decreasing regularizers
`ψ t y ≤ ψ (t + 1) y` on `K`).

For local-norm stability [Orabona2019, Lemma 7.8], given per-round functions `N : ℕ → E → ℝ`
(seminorms, norms, `ℓ¹`, or local Mahalanobis norms) such that `F t` (`timeVaryingFtrlObjective`)
satisfies quadratic growth `F t (x t) + μ t / 2 * N t (x t - y) ^ 2 ≤ F t y` (`μ t > 0`) and
`ℓ t (x t) - ℓ t y ≤ L t * N t (x t - y)` on `K`, `IsTimeVaryingFTRL.regret_le_of_localNorm` and
`IsTimeVaryingFTRL.regret_le_of_localNorm_succ` bound the regret by
`ψ T u - ψ 0 (x 0) + ∑ t, L t ^ 2 / (2 μ t)`. When `ψ t` is `μ t`-strongly convex with respect to
`N t` (`StrongConvexOnWrt`) and the losses are convex, `F t` inherits that quadratic growth
automatically (`IsTimeVaryingFTRL.regret_le_of_strongConvexOnWrt`). For `ψ t y = R y / η t` with a
`σ`-strongly convex `R` (with respect to `N`, not required to be nonnegative) and nonincreasing
`η t > 0`, shifting by `-R (x 0) / η t` preserves minimizers and makes the regularizers
nondecreasing on `K`, yielding [Orabona2019, Corollary 7.9] (`IsTimeVaryingFTRL.regret_le_div`) and
the anytime `O(√T)` regret bounds with `η t = c / √(t + 1)`
(`IsTimeVaryingFTRL.regret_le_sqrt_anytime`, `IsTimeVaryingFTRL.regret_le_sqrt_anytime_optimal`).

For a constant regularizer `ψ`, the same argument gives `IsFTRL.regret_le_wrt`,
`IsFTRL.regret_le_div_wrt`, `IsFTRL.regret_le_sqrt_wrt` for an arbitrary `N : E → ℝ`, together with
their ambient-norm forms `IsFTRL.regret_le`, `IsFTRL.regret_le_div`, `IsFTRL.regret_le_sqrt`, and
*FTRL with linearized losses* [Orabona2019, §7.3] (`IsFTRL.regret_le_of_subgradient`,
`IsFTRL.regret_le_of_hasFDerivWithinAt`).

In a real inner product space, for a nonempty complete convex `K` and `η > 0`, with the Euclidean
regularizer `‖y - x₀‖ ^ 2 / (2 η)` and linear losses `y ↦ ⟪g t, y⟫`, the FTRL iterate is the
metric projection of `x₀ - η ∑ s < t, g s` onto `K` (`isFTRL_euclidean_iff`). This is lazy
projected online gradient descent, or dual averaging [Hazan2022, §5.4.1]. `lazyOGD` runs it with
gradients `grad t (x t)` chosen at the played points (`lazyOGD_regret_le`,
`lazyOGD_regret_le_fixed`).

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.OCO.ftrlObjective`: the regularized cumulative loss
  `ψ y + ∑ s < t, ℓ s y`.
* `Cslib.MachineLearning.OnlineLearning.OCO.IsFTRL`: every `x t` minimizes `ftrlObjective ψ ℓ t`
  over `K`.
* `Cslib.MachineLearning.OnlineLearning.OCO.timeVaryingFtrlObjective`: the time-varying FTRL
  objective `ψ t y + ∑ s < t, ℓ s y`.
* `Cslib.MachineLearning.OnlineLearning.OCO.IsTimeVaryingFTRL`: every `x t` minimizes
  `timeVaryingFtrlObjective ψ ℓ t` over `K`.
* `Cslib.MachineLearning.OnlineLearning.OCO.lazyOGD`: lazy projected online gradient descent.

## Main results

* `Cslib.MachineLearning.OnlineLearning.OCO.timeVaryingFtrl_regret_eq`,
  `Cslib.MachineLearning.OnlineLearning.OCO.timeVaryingFtrl_regret_eq_succ`,
  `Cslib.MachineLearning.OnlineLearning.OCO.ftrl_regret_eq`: the FTRL regret equalities
  [Orabona2019, Lemma 7.1].
* `Cslib.MachineLearning.OnlineLearning.OCO.IsFTRL.add_sum_le`: the "be the leader" inequality
  [Hazan2022, Lemma 5.4]; `IsFTRL.regret_le_add_sum_sub` is [Hazan2022, Lemma 5.3];
  `IsTimeVaryingFTRL.regret_le_add_sum_sub` and `.regret_le_add_sum_sub_of_mono` are the
  time-varying stability bounds.
* `Cslib.MachineLearning.OnlineLearning.OCO.IsTimeVaryingFTRL.regret_le_of_localNorm`,
  `.regret_le_of_localNorm_succ`, `.regret_le_of_strongConvexOnWrt`, `.regret_le_div`,
  `.regret_le_sqrt_anytime`, `.regret_le_sqrt_anytime_optimal`: time-varying local-norm stability
  [Orabona2019, Lemma 7.8] and anytime `O(√T)` regret [Orabona2019, Corollary 7.9].
* `Cslib.MachineLearning.OnlineLearning.OCO.IsFTRL.regret_le_wrt`, `.regret_le_div_wrt`,
  `.regret_le_sqrt_wrt`, `IsFTRL.regret_le`, `.regret_le_div`, `.regret_le_sqrt`: regret bounds
  for a constant strongly convex regularizer.
* `Cslib.MachineLearning.OnlineLearning.OCO.IsFTRL.regret_le_of_subgradient`: FTRL with
  linearized losses [Orabona2019, §7.3].
* `Cslib.MachineLearning.OnlineLearning.OCO.exists_isFTRL`, `exists_isTimeVaryingFTRL`,
  `IsFTRL.unique`, `IsTimeVaryingFTRL.unique`: existence and uniqueness.
* `Cslib.MachineLearning.OnlineLearning.OCO.isFTRL_euclidean_iff`: Euclidean FTRL with linear
  losses is lazy projection [Hazan2022, §5.4.1].
* `Cslib.MachineLearning.OnlineLearning.OCO.lazyOGD_regret_le`,
  `Cslib.MachineLearning.OnlineLearning.OCO.lazyOGD_regret_le_fixed`: regret of lazy projected
  online gradient descent.

## References

* [E. Hazan, *Introduction to Online Convex Optimization*, 2nd ed.][Hazan2022]
* [F. Orabona, *A Modern Introduction to Online Learning*][Orabona2019]
-/

public section

open Finset Real Set
open scoped RealInnerProductSpace

namespace Cslib.MachineLearning.OnlineLearning.OCO

section General

variable {E : Type*}

/-- The FTRL objective at round `t`: the regularizer plus the losses of the rounds before `t`. -/
noncomputable def ftrlObjective (ψ : E → ℝ) (ℓ : ℕ → E → ℝ) (t : ℕ) (y : E) : ℝ :=
  ψ y + ∑ s ∈ range t, ℓ s y

theorem ftrlObjective_def (ψ : E → ℝ) (ℓ : ℕ → E → ℝ) (t : ℕ) (y : E) :
    ftrlObjective ψ ℓ t y = ψ y + ∑ s ∈ range t, ℓ s y := by
  rw [ftrlObjective]

@[simp] theorem ftrlObjective_zero (ψ : E → ℝ) (ℓ : ℕ → E → ℝ) (y : E) :
    ftrlObjective ψ ℓ 0 y = ψ y := by
  rw [ftrlObjective_def, range_zero, sum_empty, add_zero]

theorem ftrlObjective_succ (ψ : E → ℝ) (ℓ : ℕ → E → ℝ) (t : ℕ) (y : E) :
    ftrlObjective ψ ℓ (t + 1) y = ftrlObjective ψ ℓ t y + ℓ t y := by
  rw [ftrlObjective_def, ftrlObjective_def, sum_range_succ, add_assoc]

/-- `x` is a run of follow the regularized leader on `K` with regularizer `ψ` and losses `ℓ`
[Orabona2019, Algorithm 7.1]: every `x t` lies in `K` and minimizes `ψ + ∑ s < t, ℓ s` there. -/
structure IsFTRL (K : Set E) (ψ : E → ℝ) (ℓ : ℕ → E → ℝ) (x : ℕ → E) : Prop where
  mem : ∀ t, x t ∈ K
  isMinOn : ∀ t, IsMinOn (ftrlObjective ψ ℓ t) K (x t)

variable {K : Set E} {ψ : E → ℝ} {ℓ : ℕ → E → ℝ} {x : ℕ → E}

theorem IsFTRL.objective_le (h : IsFTRL K ψ ℓ x) (t : ℕ) {u : E} (hu : u ∈ K) :
    ftrlObjective ψ ℓ t (x t) ≤ ftrlObjective ψ ℓ t u :=
  h.isMinOn t hu

/-- **The FTRL regret equality** [Orabona2019, Lemma 7.1], for a constant regularizer. It holds
for every sequence `x` and comparator `u`; FTRL makes the last two terms `F T (x T) - F T u`
nonpositive for `u ∈ K`, where `F = ftrlObjective ψ ℓ`. -/
theorem ftrl_regret_eq (ψ : E → ℝ) (ℓ : ℕ → E → ℝ) (x : ℕ → E) (u : E) (T : ℕ) :
    ∑ t ∈ range T, (ℓ t (x t) - ℓ t u) =
      ψ u - ψ (x 0) +
        ∑ t ∈ range T, (ftrlObjective ψ ℓ t (x t) - ftrlObjective ψ ℓ (t + 1) (x (t + 1)) +
          ℓ t (x t)) +
        (ftrlObjective ψ ℓ T (x T) - ftrlObjective ψ ℓ T u) := by
  induction T with
  | zero => simp only [range_zero, sum_empty, ftrlObjective_zero]; ring
  | succ T ih =>
    rw [sum_range_succ, ih, sum_range_succ, ftrlObjective_succ ψ ℓ T u]
    ring

/-- **Be the leader** [Hazan2022, Lemma 5.4]: playing each round's minimizer one round early
does at least as well as every fixed `u ∈ K`, regularizer included. -/
theorem IsFTRL.add_sum_le (h : IsFTRL K ψ ℓ x) {u : E} (hu : u ∈ K) (T : ℕ) :
    ψ (x 0) + ∑ t ∈ range T, ℓ t (x (t + 1)) ≤ ψ u + ∑ t ∈ range T, ℓ t u := by
  induction T generalizing u with
  | zero => simpa using h.objective_le 0 hu
  | succ T ih =>
    have h2 := h.objective_le (T + 1) hu
    simp only [ftrlObjective_def, sum_range_succ] at h2 ⊢
    linarith [ih (h.mem (T + 1))]

/-- **Regret is at most stability** [Hazan2022, Lemma 5.3]: the regret of FTRL against `u ∈ K` is
at most `ψ u - ψ (x 0)` plus the stability terms `ℓ t (x t) - ℓ t (x (t + 1))`. -/
theorem IsFTRL.regret_le_add_sum_sub (h : IsFTRL K ψ ℓ x) {u : E} (hu : u ∈ K) (T : ℕ) :
    ∑ t ∈ range T, (ℓ t (x t) - ℓ t u) ≤
      ψ u - ψ (x 0) + ∑ t ∈ range T, (ℓ t (x t) - ℓ t (x (t + 1))) := by
  rw [sum_sub_distrib, sum_sub_distrib]
  linarith [h.add_sum_le hu T]

/-- **Existence of FTRL runs**: on a compact nonempty `K`, with a regularizer and losses continuous
on `K`, every round's objective has a minimizer on `K`. -/
theorem exists_isFTRL [TopologicalSpace E] (hK : IsCompact K) (hne : K.Nonempty)
    (hψ : ContinuousOn ψ K) (hℓ : ∀ t, ContinuousOn (ℓ t) K) : ∃ x, IsFTRL K ψ ℓ x := by
  choose x hx hxmin using fun t =>
    hK.exists_isMinOn hne (hψ.add (continuousOn_finsetSum _ fun s _ => hℓ s))
  exact ⟨x, hx, hxmin⟩

end General

section TimeVarying

variable {E : Type*}

/-- The time-varying FTRL objective at round `t`: the round-`t` regularizer `ψ t` plus the losses
of the rounds before `t`. -/
noncomputable def timeVaryingFtrlObjective (ψ : ℕ → E → ℝ) (ℓ : ℕ → E → ℝ) (t : ℕ) (y : E) : ℝ :=
  ψ t y + ∑ s ∈ range t, ℓ s y

theorem timeVaryingFtrlObjective_def (ψ : ℕ → E → ℝ) (ℓ : ℕ → E → ℝ) (t : ℕ) (y : E) :
    timeVaryingFtrlObjective ψ ℓ t y = ψ t y + ∑ s ∈ range t, ℓ s y := by
  rw [timeVaryingFtrlObjective]

@[simp] theorem timeVaryingFtrlObjective_zero (ψ : ℕ → E → ℝ) (ℓ : ℕ → E → ℝ) (y : E) :
    timeVaryingFtrlObjective ψ ℓ 0 y = ψ 0 y := by
  rw [timeVaryingFtrlObjective_def, range_zero, sum_empty, add_zero]

theorem timeVaryingFtrlObjective_succ (ψ : ℕ → E → ℝ) (ℓ : ℕ → E → ℝ) (t : ℕ) (y : E) :
    timeVaryingFtrlObjective ψ ℓ (t + 1) y =
      timeVaryingFtrlObjective ψ ℓ t y + ℓ t y + (ψ (t + 1) y - ψ t y) := by
  rw [timeVaryingFtrlObjective_def, timeVaryingFtrlObjective_def, sum_range_succ]
  ring

/-- `x` is a run of follow the regularized leader on `K` with time-varying regularizers `ψ` and
losses `ℓ` [Orabona2019, Algorithm 7.1]: every `x t` lies in `K` and minimizes
`ψ t + ∑ s < t, ℓ s` there. -/
structure IsTimeVaryingFTRL (K : Set E) (ψ : ℕ → E → ℝ) (ℓ : ℕ → E → ℝ) (x : ℕ → E) : Prop where
  mem : ∀ t, x t ∈ K
  isMinOn : ∀ t, IsMinOn (timeVaryingFtrlObjective ψ ℓ t) K (x t)

variable {K : Set E} {ψ : ℕ → E → ℝ} {ℓ : ℕ → E → ℝ} {x : ℕ → E}

theorem IsTimeVaryingFTRL.objective_le (h : IsTimeVaryingFTRL K ψ ℓ x) (t : ℕ) {u : E}
    (hu : u ∈ K) : timeVaryingFtrlObjective ψ ℓ t (x t) ≤ timeVaryingFtrlObjective ψ ℓ t u :=
  h.isMinOn t hu

/-- Constant-regularizer FTRL is the special case of `IsTimeVaryingFTRL` with `fun _ => ψ`. -/
theorem isTimeVaryingFTRL_const_iff {ψ₀ : E → ℝ} :
    IsTimeVaryingFTRL K (fun _ => ψ₀) ℓ x ↔ IsFTRL K ψ₀ ℓ x := by
  have hobj (t : ℕ) : timeVaryingFtrlObjective (fun _ => ψ₀) ℓ t = ftrlObjective ψ₀ ℓ t := by
    funext y
    rw [timeVaryingFtrlObjective_def, ftrlObjective_def]
  exact ⟨fun h => ⟨h.mem, fun t => hobj t ▸ h.isMinOn t⟩,
    fun h => ⟨h.mem, fun t => (hobj t).symm ▸ h.isMinOn t⟩⟩

/-- Shifting each round's regularizer by a constant independent of `y` preserves
`IsTimeVaryingFTRL`. -/
theorem IsTimeVaryingFTRL.add_const (h : IsTimeVaryingFTRL K ψ ℓ x) (c : ℕ → ℝ) :
    IsTimeVaryingFTRL K (fun t y => ψ t y + c t) ℓ x :=
  ⟨h.mem, fun t y hy => by
    have hmin := h.objective_le t hy
    change timeVaryingFtrlObjective (fun t y => ψ t y + c t) ℓ t (x t) ≤
      timeVaryingFtrlObjective (fun t y => ψ t y + c t) ℓ t y
    simp only [timeVaryingFtrlObjective_def] at hmin ⊢
    linarith⟩

/-- **The time-varying FTRL regret equality** [Orabona2019, Lemma 7.1]: holds for every sequence
`x` and comparator `u`. When `x` is an FTRL run and `u ∈ K`, the final difference
`F T (x T) - F T u` is nonpositive. -/
theorem timeVaryingFtrl_regret_eq (ψ : ℕ → E → ℝ) (ℓ : ℕ → E → ℝ) (x : ℕ → E) (u : E) (T : ℕ) :
    ∑ t ∈ range T, (ℓ t (x t) - ℓ t u) =
      ψ T u - ψ 0 (x 0) +
        ∑ t ∈ range T, (timeVaryingFtrlObjective ψ ℓ t (x t) -
          timeVaryingFtrlObjective ψ ℓ (t + 1) (x (t + 1)) + ℓ t (x t)) +
        (timeVaryingFtrlObjective ψ ℓ T (x T) - timeVaryingFtrlObjective ψ ℓ T u) := by
  induction T with
  | zero => simp only [range_zero, sum_empty, timeVaryingFtrlObjective_zero]; ring
  | succ T ih =>
    rw [sum_range_succ, ih, sum_range_succ, timeVaryingFtrlObjective_succ ψ ℓ T u]
    ring

/-- **Time-varying FTRL regret equality over `T + 1` rounds without `ψ (T + 1)`** (compare
[Orabona2019, Lemma 7.1]): isolates the final round's stability term
`F T (x T) + ℓ T (x T) - (F T u + ℓ T u)`, so only `ψ 0, …, ψ T` and `x 0, …, x T` appear. -/
theorem timeVaryingFtrl_regret_eq_succ (ψ : ℕ → E → ℝ) (ℓ : ℕ → E → ℝ) (x : ℕ → E) (u : E)
    (T : ℕ) :
    ∑ t ∈ range (T + 1), (ℓ t (x t) - ℓ t u) =
      ψ T u - ψ 0 (x 0) +
        ∑ t ∈ range T, (timeVaryingFtrlObjective ψ ℓ t (x t) -
          timeVaryingFtrlObjective ψ ℓ (t + 1) (x (t + 1)) + ℓ t (x t)) +
        (timeVaryingFtrlObjective ψ ℓ T (x T) + ℓ T (x T) -
          (timeVaryingFtrlObjective ψ ℓ T u + ℓ T u)) := by
  rw [sum_range_succ, timeVaryingFtrl_regret_eq ψ ℓ x u T]
  ring

/-- **Time-varying FTRL stability inequality** [Orabona2019, Lemma 7.1]: bounds regret by
`ψ T u - ψ 0 (x 0)` plus the per-round stability terms `ℓ t (x t) - ℓ t (x (t + 1))` minus the
regularizer increments `ψ (t + 1) (x (t + 1)) - ψ t (x (t + 1))`. -/
theorem IsTimeVaryingFTRL.regret_le_add_sum_sub (h : IsTimeVaryingFTRL K ψ ℓ x) {u : E}
    (hu : u ∈ K) (T : ℕ) :
    ∑ t ∈ range T, (ℓ t (x t) - ℓ t u) ≤
      ψ T u - ψ 0 (x 0) +
        ∑ t ∈ range T,
          (ℓ t (x t) - ℓ t (x (t + 1)) - (ψ (t + 1) (x (t + 1)) - ψ t (x (t + 1)))) := by
  rw [timeVaryingFtrl_regret_eq ψ ℓ x u T]
  have hsum : ∑ t ∈ range T, (timeVaryingFtrlObjective ψ ℓ t (x t) -
      timeVaryingFtrlObjective ψ ℓ (t + 1) (x (t + 1)) + ℓ t (x t)) ≤
      ∑ t ∈ range T,
        (ℓ t (x t) - ℓ t (x (t + 1)) - (ψ (t + 1) (x (t + 1)) - ψ t (x (t + 1)))) :=
    sum_le_sum fun t _ => by
      have hmin := h.objective_le t (h.mem (t + 1))
      rw [timeVaryingFtrlObjective_succ]
      linarith
  linarith [h.objective_le T hu]

/-- For nondecreasing regularizers (`ψ t y ≤ ψ (t + 1) y` on `K`), the regularizer increments drop
out of the time-varying FTRL stability bound. -/
theorem IsTimeVaryingFTRL.regret_le_add_sum_sub_of_mono (h : IsTimeVaryingFTRL K ψ ℓ x)
    (hmono : ∀ t, ∀ y ∈ K, ψ t y ≤ ψ (t + 1) y) {u : E} (hu : u ∈ K) (T : ℕ) :
    ∑ t ∈ range T, (ℓ t (x t) - ℓ t u) ≤
      ψ T u - ψ 0 (x 0) + ∑ t ∈ range T, (ℓ t (x t) - ℓ t (x (t + 1))) := by
  refine (h.regret_le_add_sum_sub hu T).trans ?_
  rw [add_le_add_iff_left]
  exact sum_le_sum fun t _ => by linarith [hmono t (x (t + 1)) (h.mem (t + 1))]

/-- **Existence of time-varying FTRL runs**: on a compact nonempty `K`, with regularizers and losses
continuous on `K`, every round's objective has a minimizer on `K`. -/
theorem exists_isTimeVaryingFTRL [TopologicalSpace E] (hK : IsCompact K) (hne : K.Nonempty)
    (hψ : ∀ t, ContinuousOn (ψ t) K) (hℓ : ∀ t, ContinuousOn (ℓ t) K) :
    ∃ x, IsTimeVaryingFTRL K ψ ℓ x := by
  choose x hx hxmin using fun t =>
    hK.exists_isMinOn hne ((hψ t).add (continuousOn_finsetSum _ fun s _ => hℓ s))
  exact ⟨x, hx, hxmin⟩

end TimeVarying

section LocalNorm

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E} {ψ : ℕ → E → ℝ} {ℓ : ℕ → E → ℝ}
  {x : ℕ → E}

/-- The time-varying FTRL objective inherits `StrongConvexOnWrt` from `ψ t` when the losses are
convex. -/
theorem strongConvexOnWrt_timeVaryingFtrlObjective {N : E → ℝ} {μ : ℝ} {t : ℕ}
    (hψ : StrongConvexOnWrt K N μ (ψ t)) (hℓ : ∀ s < t, ConvexOn ℝ K (ℓ s)) :
    StrongConvexOnWrt K N μ (timeVaryingFtrlObjective ψ ℓ t) := by
  suffices ∀ k ≤ t, StrongConvexOnWrt K N μ (fun y => ψ t y + ∑ s ∈ range k, ℓ s y) from
    this t le_rfl
  intro k hk
  induction k with
  | zero => simpa only [range_zero, sum_empty, add_zero] using hψ
  | succ k ih =>
    have hsum := (ih (Nat.le_of_succ_le hk)).add_convexOn (hℓ k hk)
    refine ⟨hsum.1, fun a ha b hb p q hp hq hpq => ?_⟩
    simpa only [Pi.add_apply, sum_range_succ, add_assoc] using hsum.2 ha hb hp hq hpq

/-- With `μ t`-strongly convex regularizers (`μ t > 0`) with respect to positive-definite local
norms `N t` and convex losses, the time-varying FTRL run is unique. -/
theorem IsTimeVaryingFTRL.unique {x' : ℕ → E} {N : ℕ → E → ℝ} {μ : ℕ → ℝ}
    (h : IsTimeVaryingFTRL K ψ ℓ x) (h' : IsTimeVaryingFTRL K ψ ℓ x')
    (hψ : ∀ t, StrongConvexOnWrt K (N t) (μ t) (ψ t)) (hμ : ∀ t, 0 < μ t)
    (hN : ∀ t v, N t v = 0 → v = 0) (hℓ : ∀ t, ConvexOn ℝ K (ℓ t)) : x = x' :=
  funext fun t =>
    ((strongConvexOnWrt_timeVaryingFtrlObjective (hψ t) fun s _ => hℓ s).strictConvexOn
      (hμ t) (hN t)).eq_of_isMinOn (h.isMinOn t) (h'.isMinOn t) (h.mem t) (h'.mem t)

omit [Module ℝ E] in
/-- **Local-norm stability step for time-varying FTRL** [Orabona2019, Lemma 7.8]: if `ψ t ≤ ψ (t+1)`
on `K`, `F t` satisfies local-norm quadratic growth at `x t` with modulus `μ > 0`, and
`ℓ t (x t) - ℓ t y ≤ L * N (x t - y)` on `K`, then the round-`t` stability term in the regret
equality is at most `L ^ 2 / (2 * μ)`. -/
theorem IsTimeVaryingFTRL.stability_le_of_quad_growth (h : IsTimeVaryingFTRL K ψ ℓ x) {t : ℕ}
    {N : E → ℝ} {μ L : ℝ} (hμ : 0 < μ) (hmono : ∀ y ∈ K, ψ t y ≤ ψ (t + 1) y)
    (hquad : ∀ y ∈ K, timeVaryingFtrlObjective ψ ℓ t (x t) + μ / 2 * N (x t - y) ^ 2 ≤
      timeVaryingFtrlObjective ψ ℓ t y)
    (hL : ∀ y ∈ K, ℓ t (x t) - ℓ t y ≤ L * N (x t - y)) :
    timeVaryingFtrlObjective ψ ℓ t (x t) -
        timeVaryingFtrlObjective ψ ℓ (t + 1) (x (t + 1)) + ℓ t (x t) ≤
      L ^ 2 / (2 * μ) := by
  have hy := h.mem (t + 1)
  have hst := sub_le_of_quad_growth hμ (hquad _ hy) (hL _ hy)
  rw [timeVaryingFtrlObjective_succ]
  linarith [hmono _ hy]

omit [Module ℝ E] in
/-- **Time-varying FTRL regret under local-norm quadratic growth** [Orabona2019, Lemmas 7.1, 7.8]:
if `ψ t y ≤ ψ (t + 1) y` on `K`, each `F t` satisfies local-norm quadratic growth at `x t` with
modulus `μ t > 0` and local norm `N t`, and `ℓ t (x t) - ℓ t y ≤ L t * N t (x t - y)` for `t < T`,
then against every `u ∈ K`,
`∑ t < T, (ℓ t (x t) - ℓ t u) ≤ ψ T u - ψ 0 (x 0) + ∑ t < T, L t ^ 2 / (2 * μ t)`. -/
theorem IsTimeVaryingFTRL.regret_le_of_localNorm (h : IsTimeVaryingFTRL K ψ ℓ x)
    {N : ℕ → E → ℝ} {μ L : ℕ → ℝ} {T : ℕ}
    (hmono : ∀ t < T, ∀ y ∈ K, ψ t y ≤ ψ (t + 1) y)
    (hμ : ∀ t < T, 0 < μ t)
    (hquad : ∀ t < T, ∀ y ∈ K,
      timeVaryingFtrlObjective ψ ℓ t (x t) + μ t / 2 * N t (x t - y) ^ 2 ≤
        timeVaryingFtrlObjective ψ ℓ t y)
    (hL : ∀ t < T, ∀ y ∈ K, ℓ t (x t) - ℓ t y ≤ L t * N t (x t - y))
    {u : E} (hu : u ∈ K) :
    ∑ t ∈ range T, (ℓ t (x t) - ℓ t u) ≤
      ψ T u - ψ 0 (x 0) + ∑ t ∈ range T, L t ^ 2 / (2 * μ t) := by
  rw [timeVaryingFtrl_regret_eq ψ ℓ x u T]
  have hsum : ∑ t ∈ range T, (timeVaryingFtrlObjective ψ ℓ t (x t) -
      timeVaryingFtrlObjective ψ ℓ (t + 1) (x (t + 1)) + ℓ t (x t)) ≤
      ∑ t ∈ range T, L t ^ 2 / (2 * μ t) :=
    sum_le_sum fun t ht =>
      have hlt := mem_range.mp ht
      h.stability_le_of_quad_growth (hμ t hlt) (hmono t hlt) (hquad t hlt) (hL t hlt)
  linarith [h.objective_le T hu]

omit [Module ℝ E] in
/-- **Time-varying FTRL regret over `T + 1` rounds without `ψ (T + 1)`**: uses the `T`-th
regularizer `ψ T u` rather than `ψ (T + 1) u`, by applying local-norm stability directly to
`F T (x T) + ℓ T (x T) - (F T u + ℓ T u)`. -/
theorem IsTimeVaryingFTRL.regret_le_of_localNorm_succ (h : IsTimeVaryingFTRL K ψ ℓ x)
    {N : ℕ → E → ℝ} {μ L : ℕ → ℝ} {T : ℕ}
    (hmono : ∀ t < T, ∀ y ∈ K, ψ t y ≤ ψ (t + 1) y)
    (hμ : ∀ t ≤ T, 0 < μ t)
    (hquad : ∀ t ≤ T, ∀ y ∈ K,
      timeVaryingFtrlObjective ψ ℓ t (x t) + μ t / 2 * N t (x t - y) ^ 2 ≤
        timeVaryingFtrlObjective ψ ℓ t y)
    (hL : ∀ t ≤ T, ∀ y ∈ K, ℓ t (x t) - ℓ t y ≤ L t * N t (x t - y))
    {u : E} (hu : u ∈ K) :
    ∑ t ∈ range (T + 1), (ℓ t (x t) - ℓ t u) ≤
      ψ T u - ψ 0 (x 0) + ∑ t ∈ range (T + 1), L t ^ 2 / (2 * μ t) := by
  rw [timeVaryingFtrl_regret_eq_succ ψ ℓ x u T, sum_range_succ]
  have hsum : ∑ t ∈ range T, (timeVaryingFtrlObjective ψ ℓ t (x t) -
      timeVaryingFtrlObjective ψ ℓ (t + 1) (x (t + 1)) + ℓ t (x t)) ≤
      ∑ t ∈ range T, L t ^ 2 / (2 * μ t) :=
    sum_le_sum fun t ht =>
      have hlt := mem_range.mp ht
      h.stability_le_of_quad_growth (hμ t hlt.le) (hmono t hlt) (hquad t hlt.le) (hL t hlt.le)
  have hlast := sub_le_of_quad_growth (hμ T le_rfl) (hquad T le_rfl u hu) (hL T le_rfl u hu)
  linarith

/-- **Time-varying FTRL regret with local-norm strongly convex regularizers** [Orabona2019,
Lemmas 7.1 and 7.8]. -/
theorem IsTimeVaryingFTRL.regret_le_of_strongConvexOnWrt (h : IsTimeVaryingFTRL K ψ ℓ x)
    {N : ℕ → E → ℝ} {μ L : ℕ → ℝ} {T : ℕ}
    (hmono : ∀ t < T, ∀ y ∈ K, ψ t y ≤ ψ (t + 1) y)
    (hψ : ∀ t < T, StrongConvexOnWrt K (N t) (μ t) (ψ t)) (hμ : ∀ t < T, 0 < μ t)
    (hℓ : ∀ t < T, ConvexOn ℝ K (ℓ t))
    (hL : ∀ t < T, ∀ y ∈ K, ℓ t (x t) - ℓ t y ≤ L t * N t (x t - y))
    {u : E} (hu : u ∈ K) :
    ∑ t ∈ range T, (ℓ t (x t) - ℓ t u) ≤
      ψ T u - ψ 0 (x 0) + ∑ t ∈ range T, L t ^ 2 / (2 * μ t) :=
  h.regret_le_of_localNorm hmono hμ
    (fun t ht _ hy =>
      (strongConvexOnWrt_timeVaryingFtrlObjective (hψ t ht)
        fun s hs => hℓ s (lt_trans hs ht)).add_le_of_isMinOn (h.mem t) (h.isMinOn t) hy)
    hL hu

/-- **Time-varying FTRL regret over `T + 1` rounds with local-norm strongly convex regularizers**,
using `ψ T u` rather than `ψ (T + 1) u`. -/
theorem IsTimeVaryingFTRL.regret_le_of_strongConvexOnWrt_succ (h : IsTimeVaryingFTRL K ψ ℓ x)
    {N : ℕ → E → ℝ} {μ L : ℕ → ℝ} {T : ℕ}
    (hmono : ∀ t < T, ∀ y ∈ K, ψ t y ≤ ψ (t + 1) y)
    (hψ : ∀ t ≤ T, StrongConvexOnWrt K (N t) (μ t) (ψ t)) (hμ : ∀ t ≤ T, 0 < μ t)
    (hℓ : ∀ t < T, ConvexOn ℝ K (ℓ t))
    (hL : ∀ t ≤ T, ∀ y ∈ K, ℓ t (x t) - ℓ t y ≤ L t * N t (x t - y))
    {u : E} (hu : u ∈ K) :
    ∑ t ∈ range (T + 1), (ℓ t (x t) - ℓ t u) ≤
      ψ T u - ψ 0 (x 0) + ∑ t ∈ range (T + 1), L t ^ 2 / (2 * μ t) :=
  h.regret_le_of_localNorm_succ hmono hμ
    (fun t ht _ hy =>
      (strongConvexOnWrt_timeVaryingFtrlObjective (hψ t ht)
        fun s hs => hℓ s (lt_of_lt_of_le hs ht)).add_le_of_isMinOn (h.mem t) (h.isMinOn t) hy)
    hL hu

/-- **Time-varying learning rate** [Orabona2019, Corollary 7.9]: FTRL with regularizers
`ψ t y = R y / η t`, for a `σ`-strongly convex `R` (with respect to `N`, not required to be
nonnegative) and positive nonincreasing learning rates `η`, has regret over `T + 1` rounds at most
`(R u - R (x 0)) / η T + ∑ t ≤ T, η t * L t ^ 2 / (2 * σ)` against every `u ∈ K`. -/
theorem IsTimeVaryingFTRL.regret_le_div {R N : E → ℝ} {η L : ℕ → ℝ} {σ : ℝ} {T : ℕ}
    (h : IsTimeVaryingFTRL K (fun t y => R y / η t) ℓ x)
    (hR : StrongConvexOnWrt K N σ R) (hσ : 0 < σ)
    (hη : ∀ t, 0 < η t) (hanti : Antitone η) (hℓ : ∀ t < T, ConvexOn ℝ K (ℓ t))
    (hL : ∀ t ≤ T, ∀ y ∈ K, ℓ t (x t) - ℓ t y ≤ L t * N (x t - y))
    {u : E} (hu : u ∈ K) :
    ∑ t ∈ range (T + 1), (ℓ t (x t) - ℓ t u) ≤
      (R u - R (x 0)) / η T + ∑ t ∈ range (T + 1), η t * L t ^ 2 / (2 * σ) := by
  have hshift : IsTimeVaryingFTRL K (fun t y => (R y - R (x 0)) / η t) ℓ x := by
    convert h.add_const (fun t => -(R (x 0) / η t)) using 1
    funext t y
    ring
  have hR0 : ∀ y ∈ K, 0 ≤ R y - R (x 0) := fun y hy => by
    have h0 := h.objective_le 0 hy
    simp only [timeVaryingFtrlObjective_zero] at h0
    rw [div_le_div_iff_of_pos_right (hη 0)] at h0
    linarith
  have hmono : ∀ t < T, ∀ y ∈ K,
      (R y - R (x 0)) / η t ≤ (R y - R (x 0)) / η (t + 1) := fun t _ y hy =>
    div_le_div_of_nonneg_left (hR0 y hy) (hη (t + 1)) (hanti (Nat.le_succ t))
  have hψ : ∀ t ≤ T, StrongConvexOnWrt K N ((η t)⁻¹ * σ) (fun y => (R y - R (x 0)) / η t) :=
    fun t _ => by
      have hsub : StrongConvexOnWrt K N σ (fun y => R y + (-R (x 0))) := hR.add_const (-R (x 0))
      have hsc := hsub.smul (inv_nonneg.mpr (hη t).le)
      convert hsc using 1
      funext y
      ring
  have hb := hshift.regret_le_of_strongConvexOnWrt_succ hmono hψ
    (fun t _ => mul_pos (inv_pos.mpr (hη t)) hσ) hℓ hL hu
  simp only [sub_self, zero_div, sub_zero] at hb
  exact hb.trans_eq (congrArg _ (sum_congr rfl fun t _ => by
    have hηt := (hη t).ne'
    field_simp))

/-- **Anytime `O(√T)` regret for time-varying FTRL** [Orabona2019, Corollary 7.9]: with
`η t = c / √(t + 1)` (`c > 0`), a `σ`-strongly convex `R` (w.r.t. `N`) with oscillation at most
`D ^ 2` on `K`, convex losses and `ℓ t (x t) - ℓ t y ≤ L * N (x t - y)`, the regret over any
horizon `T : ℕ` against every `u ∈ K` is at most `(D ^ 2 / c + c * L ^ 2 / σ) * √T`. -/
theorem IsTimeVaryingFTRL.regret_le_sqrt_anytime {R N : E → ℝ} {σ c D L : ℝ} {T : ℕ}
    (hσ : 0 < σ) (hc : 0 < c)
    (h : IsTimeVaryingFTRL K (fun t y => R y / (c / √((t : ℝ) + 1))) ℓ x)
    (hR : StrongConvexOnWrt K N σ R) (hRD : ∀ y ∈ K, ∀ z ∈ K, R y - R z ≤ D ^ 2)
    (hℓ : ∀ t < T, ConvexOn ℝ K (ℓ t))
    (hL : ∀ t < T, ∀ y ∈ K, ℓ t (x t) - ℓ t y ≤ L * N (x t - y))
    {u : E} (hu : u ∈ K) :
    ∑ t ∈ range T, (ℓ t (x t) - ℓ t u) ≤ (D ^ 2 / c + c * L ^ 2 / σ) * √(T : ℝ) := by
  cases T with
  | zero => simp
  | succ m =>
    set η : ℕ → ℝ := fun t => c / √((t : ℝ) + 1) with hηdef
    have hη : ∀ t, 0 < η t := fun t => div_pos hc (sqrt_pos.mpr (by positivity))
    have hanti : Antitone η := fun a b hab => by simp only [hηdef]; gcongr
    have hb := h.regret_le_div hR hσ hη hanti (fun t ht => hℓ t (Nat.lt_succ_of_lt ht))
      (L := fun _ => L) (fun t ht => hL t (Nat.lt_succ_iff.mpr ht)) hu
    change ∑ t ∈ range (m + 1), (ℓ t (x t) - ℓ t u) ≤
      (R u - R (x 0)) / η m + ∑ t ∈ range (m + 1), η t * L ^ 2 / (2 * σ) at hb
    have h1 : (R u - R (x 0)) / η m ≤ D ^ 2 / c * √((m : ℝ) + 1) := by
      have hD2 := hRD u hu (x 0) (h.mem 0)
      have hsq : 0 < √((m : ℝ) + 1) := sqrt_pos.mpr (by positivity)
      calc (R u - R (x 0)) / η m ≤ D ^ 2 / η m :=
            div_le_div_of_nonneg_right hD2 (hη m).le
        _ = D ^ 2 / c * √((m : ℝ) + 1) := by simp only [hηdef]; field_simp
    have h2 : ∑ t ∈ range (m + 1), η t * L ^ 2 / (2 * σ) ≤
        c * L ^ 2 / σ * √((m : ℝ) + 1) := by
      have hrew : ∑ t ∈ range (m + 1), η t * L ^ 2 / (2 * σ) =
          c * L ^ 2 / (2 * σ) * ∑ t ∈ range (m + 1), 1 / √((t : ℝ) + 1) := by
        rw [mul_sum]
        exact sum_congr rfl fun t _ => by simp only [hηdef]; ring
      rw [hrew]
      have hsum := (sum_range_one_div_sqrt_succ_le m).trans (by linarith :
        2 * √((m : ℝ) + 1) - 1 ≤ 2 * √((m : ℝ) + 1))
      calc c * L ^ 2 / (2 * σ) * ∑ t ∈ range (m + 1), 1 / √((t : ℝ) + 1)
          ≤ c * L ^ 2 / (2 * σ) * (2 * √((m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = c * L ^ 2 / σ * √((m : ℝ) + 1) := by ring
    push_cast
    linarith

/-- **Optimally tuned anytime `O(√T)` regret for time-varying FTRL**: choosing
`η t = (D * √σ / L) / √(t + 1)` gives regret at most `2 * D * L * √(T / σ)` for every horizon
`T : ℕ` against every `u ∈ K`. -/
theorem IsTimeVaryingFTRL.regret_le_sqrt_anytime_optimal {R N : E → ℝ} {σ D L : ℝ} {T : ℕ}
    (hσ : 0 < σ) (hD : 0 < D) (hL0 : 0 < L)
    (h : IsTimeVaryingFTRL K (fun t y => R y / ((D * √σ / L) / √((t : ℝ) + 1))) ℓ x)
    (hR : StrongConvexOnWrt K N σ R) (hRD : ∀ y ∈ K, ∀ z ∈ K, R y - R z ≤ D ^ 2)
    (hℓ : ∀ t < T, ConvexOn ℝ K (ℓ t))
    (hL : ∀ t < T, ∀ y ∈ K, ℓ t (x t) - ℓ t y ≤ L * N (x t - y))
    {u : E} (hu : u ∈ K) :
    ∑ t ∈ range T, (ℓ t (x t) - ℓ t u) ≤ 2 * D * L * √(T / σ) := by
  have hc : 0 < D * √σ / L := by positivity
  refine (h.regret_le_sqrt_anytime hσ hc hR hRD hℓ hL hu).trans_eq ?_
  have hsσ : 0 < √σ := sqrt_pos.mpr hσ
  rw [sqrt_div (Nat.cast_nonneg T)]
  field_simp
  rw [sq_sqrt hσ.le]
  ring

/-- **Constant-regularizer FTRL regret with respect to an arbitrary `N : E → ℝ`**
([Orabona2019, Lemmas 7.1 and 7.8]): covers `ℓ¹`, `ℓ²` or any non-ambient norm. -/
theorem IsFTRL.regret_le_wrt {ψ₀ N : E → ℝ} {μ : ℝ} {L : ℕ → ℝ} {T : ℕ}
    (h : IsFTRL K ψ₀ ℓ x) (hψ : StrongConvexOnWrt K N μ ψ₀) (hμ : 0 < μ)
    (hℓ : ∀ t < T, ConvexOn ℝ K (ℓ t))
    (hL : ∀ t < T, ∀ y ∈ K, ℓ t (x t) - ℓ t y ≤ L t * N (x t - y))
    {u : E} (hu : u ∈ K) :
    ∑ t ∈ range T, (ℓ t (x t) - ℓ t u) ≤
      ψ₀ u - ψ₀ (x 0) + ∑ t ∈ range T, L t ^ 2 / (2 * μ) :=
  (isTimeVaryingFTRL_const_iff.mpr h).regret_le_of_strongConvexOnWrt
    (fun _ _ _ _ => le_rfl) (fun _ _ => hψ) (fun _ _ => hμ) hℓ hL hu

/-- **Constant learning rate with respect to `N : E → ℝ`**: FTRL with regularizer `R / η` for a
`σ`-strongly convex `R` (w.r.t. `N`) and `σ, η > 0` has regret at most
`(R u - R (x 0)) / η + η / (2 * σ) * ∑ t < T, L t ^ 2` against every `u ∈ K`. -/
theorem IsFTRL.regret_le_div_wrt {R N : E → ℝ} {η σ : ℝ} {L : ℕ → ℝ} {T : ℕ}
    (h : IsFTRL K (fun y => R y / η) ℓ x)
    (hR : StrongConvexOnWrt K N σ R) (hσ : 0 < σ) (hη : 0 < η)
    (hℓ : ∀ t < T, ConvexOn ℝ K (ℓ t))
    (hL : ∀ t < T, ∀ y ∈ K, ℓ t (x t) - ℓ t y ≤ L t * N (x t - y))
    {u : E} (hu : u ∈ K) :
    ∑ t ∈ range T, (ℓ t (x t) - ℓ t u) ≤
      (R u - R (x 0)) / η + η / (2 * σ) * ∑ t ∈ range T, L t ^ 2 := by
  have hscale : StrongConvexOnWrt K N (η⁻¹ * σ) fun y => R y / η := by
    simpa only [div_eq_inv_mul] using hR.smul (inv_nonneg.mpr hη.le)
  rw [sub_div, mul_sum]
  exact (h.regret_le_wrt hscale (mul_pos (inv_pos.mpr hη) hσ) hℓ hL hu).trans_eq
    (congrArg _ (sum_congr rfl fun _ _ => by field_simp))

/-- **Tuned learning rate with respect to `N : E → ℝ`**: if `R` is `σ`-strongly convex (w.r.t. `N`)
with `R y - R z ≤ D ^ 2` on `K`, the losses are convex and `ℓ t (x t) - ℓ t y ≤ L * N (x t - y)`
for `t < T`, then FTRL with regularizer `R / (D / L * √(2 * σ / T))` has regret at most
`D * L * √(2 * T / σ)` over `T ≥ 1` rounds against every `u ∈ K`. -/
theorem IsFTRL.regret_le_sqrt_wrt {R N : E → ℝ} {σ D L : ℝ} {T : ℕ} (hσ : 0 < σ) (hD : 0 < D)
    (hL0 : 0 < L) (hT : 0 < T)
    (h : IsFTRL K (fun y => R y / (D / L * √(2 * σ / T))) ℓ x) (hR : StrongConvexOnWrt K N σ R)
    (hRD : ∀ y ∈ K, ∀ z ∈ K, R y - R z ≤ D ^ 2) (hℓ : ∀ t < T, ConvexOn ℝ K (ℓ t))
    (hL : ∀ t < T, ∀ y ∈ K, ℓ t (x t) - ℓ t y ≤ L * N (x t - y)) {u : E} (hu : u ∈ K) :
    ∑ t ∈ range T, (ℓ t (x t) - ℓ t u) ≤ D * L * √(2 * T / σ) := by
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  set s := √(2 * σ / T) with hs
  have hs0 : 0 < s := sqrt_pos.mpr (by positivity)
  have hss : s * s = 2 * σ / T := mul_self_sqrt (by positivity)
  have hη : 0 < D / L * s := by positivity
  have hb := h.regret_le_div_wrt hR hσ hη hℓ (L := fun _ => L) hL hu
  have hD2 := hRD u hu (x 0) (h.mem 0)
  simp only [sum_const, card_range, nsmul_eq_mul] at hb
  have hsq : √(2 * T / σ) = 2 / s := by
    rw [eq_div_iff hs0.ne', hs, ← sqrt_mul (by positivity)]
    have : 2 * (T : ℝ) / σ * (2 * σ / T) = 2 ^ 2 := by field_simp
    rw [this, sqrt_sq (by norm_num)]
  have e1 : (R u - R (x 0)) / (D / L * s) ≤ D * L / s := by
    rw [div_le_div_iff₀ hη hs0]
    calc (R u - R (x 0)) * s ≤ D ^ 2 * s := mul_le_mul_of_nonneg_right hD2 hs0.le
      _ = D * L * (D / L * s) := by field_simp
  have e2 : D / L * s / (2 * σ) * (T * L ^ 2) = D * L / s := by
    rw [eq_div_iff hs0.ne']
    calc D / L * s / (2 * σ) * (T * L ^ 2) * s = D * L * T * (s * s) / (2 * σ) := by
          field_simp
      _ = D * L := by
          rw [hss]
          field_simp
  rw [hsq, show D * L * (2 / s) = D * L / s + D * L / s by ring]
  linarith

end LocalNorm

section StronglyConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {ψ : E → ℝ}
  {ℓ : ℕ → E → ℝ} {x : ℕ → E} {μ : ℝ}

/-- The FTRL objective inherits the strong convexity of the regularizer. -/
theorem strongConvexOn_ftrlObjective (hψ : StrongConvexOn K μ ψ)
    (hℓ : ∀ t, ConvexOn ℝ K (ℓ t)) (t : ℕ) : StrongConvexOn K μ (ftrlObjective ψ ℓ t) := by
  induction t with
  | zero => simpa [funext (ftrlObjective_zero ψ ℓ)] using hψ
  | succ t ih => simpa [funext (ftrlObjective_succ ψ ℓ t), Pi.add_def] using ih.add_convexOn (hℓ t)

/-- With a `μ`-strongly convex regularizer (`μ > 0`) and convex losses, the FTRL run is unique. -/
theorem IsFTRL.unique {x' : ℕ → E} (h : IsFTRL K ψ ℓ x) (h' : IsFTRL K ψ ℓ x')
    (hψ : StrongConvexOn K μ ψ) (hμ : 0 < μ) (hℓ : ∀ t, ConvexOn ℝ K (ℓ t)) : x = x' :=
  funext fun t => ((strongConvexOn_ftrlObjective hψ hℓ t).strictConvexOn hμ).eq_of_isMinOn
    (h.isMinOn t) (h'.isMinOn t) (h.mem t) (h'.mem t)

/-- **Stability of FTRL** (compare [Orabona2019, Lemma 7.8]): with a `μ`-strongly convex
regularizer and convex losses, if `ℓ t (x t) - ℓ t y ≤ L * ‖x t - y‖` for `y ∈ K`, then the
stability term of round `t` in the regret equality is at most `L ^ 2 / (2 μ)`. -/
theorem IsFTRL.stability_le (h : IsFTRL K ψ ℓ x) (hψ : StrongConvexOn K μ ψ) (hμ : 0 < μ)
    (hℓ : ∀ t, ConvexOn ℝ K (ℓ t)) {t : ℕ} {L : ℝ}
    (hL : ∀ y ∈ K, ℓ t (x t) - ℓ t y ≤ L * ‖x t - y‖) :
    ftrlObjective ψ ℓ t (x t) - ftrlObjective ψ ℓ (t + 1) (x (t + 1)) + ℓ t (x t) ≤
      L ^ 2 / (2 * μ) := by
  rw [ftrlObjective_succ]
  linarith [(strongConvexOn_ftrlObjective hψ hℓ t).sub_le_of_isMinOn hμ (h.mem t) (h.isMinOn t)
    (h.mem (t + 1)) (ℓ := ℓ t) (hL _ (h.mem (t + 1)))]

/-- **Regret of FTRL with a strongly convex regularizer** ([Orabona2019, Lemmas 7.1 and 7.8];
compare [Hazan2022, Theorem 5.2]). If `ψ` is `μ`-strongly convex on `K` with `μ > 0`, the losses
are convex on `K` and `ℓ t (x t) - ℓ t y ≤ L t * ‖x t - y‖` for `y ∈ K` (for instance, `ℓ t` is
`L t`-Lipschitz on `K`), then the regret against every `u ∈ K` is at most
`ψ u - ψ (x 0) + ∑ t < T, L t ^ 2 / (2 μ)`. -/
theorem IsFTRL.regret_le (h : IsFTRL K ψ ℓ x) (hψ : StrongConvexOn K μ ψ) (hμ : 0 < μ)
    (hℓ : ∀ t, ConvexOn ℝ K (ℓ t)) {L : ℕ → ℝ}
    (hL : ∀ t, ∀ y ∈ K, ℓ t (x t) - ℓ t y ≤ L t * ‖x t - y‖) {u : E} (hu : u ∈ K) (T : ℕ) :
    ∑ t ∈ range T, (ℓ t (x t) - ℓ t u) ≤
      ψ u - ψ (x 0) + ∑ t ∈ range T, L t ^ 2 / (2 * μ) :=
  h.regret_le_wrt (strongConvexOn_iff_wrt_norm.mp hψ) hμ (fun t _ => hℓ t) (fun t _ => hL t) hu

/-- **Constant learning rate** ([Orabona2019, Corollary 7.9] with `η_t = η`): FTRL with the
regularizer `R / η`, for a `σ`-strongly convex `R` with `σ, η > 0`, has regret at most
`(R u - R (x 0)) / η + η / (2 σ) ∑ t < T, L t ^ 2` against every `u ∈ K`. Since `x 0` minimizes
`R` on `K`, `R u - R (x 0) = R u - min_K R`. -/
theorem IsFTRL.regret_le_div {R : E → ℝ} {η σ : ℝ} (h : IsFTRL K (fun y => R y / η) ℓ x)
    (hR : StrongConvexOn K σ R) (hσ : 0 < σ) (hη : 0 < η) (hℓ : ∀ t, ConvexOn ℝ K (ℓ t))
    {L : ℕ → ℝ} (hL : ∀ t, ∀ y ∈ K, ℓ t (x t) - ℓ t y ≤ L t * ‖x t - y‖) {u : E} (hu : u ∈ K)
    (T : ℕ) :
    ∑ t ∈ range T, (ℓ t (x t) - ℓ t u) ≤
      (R u - R (x 0)) / η + η / (2 * σ) * ∑ t ∈ range T, L t ^ 2 :=
  h.regret_le_div_wrt (strongConvexOn_iff_wrt_norm.mp hR) hσ hη (fun t _ => hℓ t)
    (fun t _ => hL t) hu

/-- **Tuned learning rate.** If `R` is `σ`-strongly convex on `K` with `R y - R z ≤ D ^ 2` for
`y z ∈ K`, the losses are convex and `ℓ t (x t) - ℓ t y ≤ L * ‖x t - y‖` on `K`, then FTRL with
regularizer `R / η` for `η = D / L * √(2 σ / T)` has regret at most `D L √(2 T / σ)` over
`T ≥ 1` rounds against every `u ∈ K`. -/
theorem IsFTRL.regret_le_sqrt {R : E → ℝ} {σ D L : ℝ} {T : ℕ} (hσ : 0 < σ) (hD : 0 < D)
    (hL0 : 0 < L) (hT : 0 < T)
    (h : IsFTRL K (fun y => R y / (D / L * √(2 * σ / T))) ℓ x) (hR : StrongConvexOn K σ R)
    (hRD : ∀ y ∈ K, ∀ z ∈ K, R y - R z ≤ D ^ 2) (hℓ : ∀ t, ConvexOn ℝ K (ℓ t))
    (hL : ∀ t, ∀ y ∈ K, ℓ t (x t) - ℓ t y ≤ L * ‖x t - y‖) {u : E} (hu : u ∈ K) :
    ∑ t ∈ range T, (ℓ t (x t) - ℓ t u) ≤ D * L * √(2 * T / σ) :=
  h.regret_le_sqrt_wrt hσ hD hL0 hT (strongConvexOn_iff_wrt_norm.mp hR) hRD (fun t _ => hℓ t)
    (fun t _ => hL t) hu

/-- **FTRL with linearized losses** [Orabona2019, §7.3]: run FTRL on the linear losses given by
subgradients `g t` of convex losses `f t` at the played points, i.e.
`f t (x t) + g t (y - x t) ≤ f t y` for `y ∈ K`. With a `μ`-strongly convex regularizer, the
regret on the losses `f t` against every `u ∈ K` is at most
`ψ u - ψ (x 0) + ∑ t < T, ‖g t‖ ^ 2 / (2 μ)`, with the operator norm (dual norm) `‖g t‖`. The
`g t` may depend on `x t`, so this covers gradients revealed at the played points. -/
theorem IsFTRL.regret_le_of_subgradient {f : ℕ → E → ℝ} {g : ℕ → E →L[ℝ] ℝ}
    (h : IsFTRL K ψ (fun t y => g t y) x) (hψ : StrongConvexOn K μ ψ) (hμ : 0 < μ)
    (hsub : ∀ t, ∀ y ∈ K, f t (x t) + g t (y - x t) ≤ f t y) {u : E} (hu : u ∈ K) (T : ℕ) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤ ψ u - ψ (x 0) + ∑ t ∈ range T, ‖g t‖ ^ 2 / (2 * μ) := by
  refine (sum_le_sum fun t _ => ?_).trans
    (h.regret_le hψ hμ (fun t => (g t).toLinearMap.convexOn hψ.1) (L := fun t => ‖g t‖)
      (fun t y _ => (le_norm_self _).trans (map_sub (g t) _ _ ▸ (g t).le_opNorm _)) hu T)
  have := hsub t u hu
  rw [map_sub] at this; linarith

/-- FTRL with linearized losses for convex losses `f t` differentiable within `K` at the played
points, with derivatives `f' t` (`IsFTRL.regret_le_of_subgradient` with `g t = f' t`). -/
theorem IsFTRL.regret_le_of_hasFDerivWithinAt {f : ℕ → E → ℝ} {f' : ℕ → E →L[ℝ] ℝ}
    (h : IsFTRL K ψ (fun t y => f' t y) x) (hψ : StrongConvexOn K μ ψ) (hμ : 0 < μ)
    (hf : ∀ t, ConvexOn ℝ K (f t)) (hd : ∀ t, HasFDerivWithinAt (f t) (f' t) K (x t))
    {u : E} (hu : u ∈ K) (T : ℕ) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      ψ u - ψ (x 0) + ∑ t ∈ range T, ‖f' t‖ ^ 2 / (2 * μ) :=
  h.regret_le_of_subgradient hψ hμ
    (fun t _ hy => (hf t).add_le_of_hasFDerivWithinAt (h.mem t) hy (hd t)) hu T

end StronglyConvex

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E} {η : ℝ}
  {x₀ : E}

/-- The Euclidean FTRL objective with linear losses is, up to a constant, a scaled squared
distance to `x₀ - η ∑ s < t, g s`. -/
private theorem ftrlObjective_euclidean (hη : 0 < η) (g : ℕ → E) (t : ℕ) (y : E) :
    ftrlObjective (fun y => ‖y - x₀‖ ^ 2 / (2 * η)) (fun s y => ⟪g s, y⟫) t y =
      ‖y - (x₀ - η • ∑ s ∈ range t, g s)‖ ^ 2 / (2 * η) +
        (⟪∑ s ∈ range t, g s, x₀⟫ - η / 2 * ‖∑ s ∈ range t, g s‖ ^ 2) := by
  rw [ftrlObjective_def, ← sum_inner]
  set G := ∑ s ∈ range t, g s
  rw [sub_sub_eq_add_sub, add_sub_right_comm, norm_add_sq_real, inner_smul_right, norm_smul,
    mul_pow, norm_of_nonneg hη.le, inner_sub_left, real_inner_comm G y, real_inner_comm G x₀]
  field_simp
  ring

/-- **Euclidean FTRL is lazy projection** [Hazan2022, §5.4.1]: with the regularizer
`‖y - x₀‖ ^ 2 / (2 η)` and linear losses `y ↦ ⟪g t, y⟫`, a sequence is an FTRL run on a nonempty
complete convex `K` iff each `x t` is the metric projection of `x₀ - η ∑ s < t, g s` onto `K`. -/
theorem isFTRL_euclidean_iff (hne : K.Nonempty) (hc : IsComplete K) (hK : Convex ℝ K)
    (hη : 0 < η) (g : ℕ → E) (x : ℕ → E) :
    IsFTRL K (fun y => ‖y - x₀‖ ^ 2 / (2 * η)) (fun t y => ⟪g t, y⟫) x ↔
      ∀ t, x t = metricProjection K (x₀ - η • ∑ s ∈ range t, g s) := by
  have key : ∀ t, ∀ z ∈ K, IsMinOn (ftrlObjective (fun y => ‖y - x₀‖ ^ 2 / (2 * η))
      (fun s y => ⟪g s, y⟫) t) K z ↔
      ∀ w ∈ K, ‖x₀ - η • ∑ s ∈ range t, g s - z‖ ≤ ‖x₀ - η • ∑ s ∈ range t, g s - w‖ := by
    intro t z _
    simp only [isMinOn_iff, ftrlObjective_euclidean hη, add_le_add_iff_right]
    refine forall₂_congr fun w _ => ?_
    rw [div_le_div_iff_of_pos_right (by positivity), norm_sub_rev z, norm_sub_rev w,
      sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  refine ⟨fun h t => ((metricProjection_eq_iff_forall_norm_le hc hK (h.mem t)).mpr
    ((key t (x t) (h.mem t)).mp (h.isMinOn t))).symm, fun h => ?_⟩
  have hmem (t) : x t ∈ K := h t ▸ metricProjection_mem hne hc hK _
  exact ⟨hmem, fun t => (key t (x t) (hmem t)).mpr
    ((metricProjection_eq_iff_forall_norm_le hc hK (hmem t)).mp (h t).symm)⟩

/-- The unprojected state of lazy projected online gradient descent: `y 0 = x₀` and
`y (t + 1) = y t - η • grad t (Π_K (y t))`. -/
noncomputable def lazyOGDState (K : Set E) (η : ℝ) (grad : ℕ → E → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | t + 1 =>
    lazyOGDState K η grad x₀ t - η • grad t (metricProjection K (lazyOGDState K η grad x₀ t))

/-- **Lazy projected online gradient descent** [Hazan2022, §5.4.1]: play the metric projection
onto `K` of the unprojected state, which accumulates the gradients revealed at the played points.
-/
noncomputable def lazyOGD (K : Set E) (η : ℝ) (grad : ℕ → E → E) (x₀ : E) (t : ℕ) : E :=
  metricProjection K (lazyOGDState K η grad x₀ t)

variable {grad : ℕ → E → E}

@[simp] theorem lazyOGDState_zero : lazyOGDState K η grad x₀ 0 = x₀ := by
  rw [lazyOGDState]

theorem lazyOGDState_succ (t : ℕ) :
    lazyOGDState K η grad x₀ (t + 1) =
      lazyOGDState K η grad x₀ t - η • grad t (lazyOGD K η grad x₀ t) := by
  rw [lazyOGDState, lazyOGD]

theorem lazyOGD_def (t : ℕ) :
    lazyOGD K η grad x₀ t = metricProjection K (lazyOGDState K η grad x₀ t) := by
  rw [lazyOGD]

/-- The unprojected state is `x₀` minus `η` times the sum of the gradients revealed so far. -/
theorem lazyOGDState_eq (t : ℕ) :
    lazyOGDState K η grad x₀ t = x₀ - η • ∑ s ∈ range t, grad s (lazyOGD K η grad x₀ s) := by
  induction t with
  | zero => rw [lazyOGDState_zero, range_zero, sum_empty, smul_zero, sub_zero]
  | succ t ih => rw [lazyOGDState_succ, ih, sum_range_succ, smul_add, sub_sub]

/-- Lazy projected online gradient descent is FTRL with the Euclidean regularizer
`‖y - x₀‖ ^ 2 / (2 η)` on the linear losses `y ↦ ⟪grad t (x t), y⟫` given by the gradients at the
played points. -/
theorem isFTRL_lazyOGD (hne : K.Nonempty) (hc : IsComplete K) (hK : Convex ℝ K) (hη : 0 < η) :
    IsFTRL K (fun y => ‖y - x₀‖ ^ 2 / (2 * η))
      (fun t y => ⟪grad t (lazyOGD K η grad x₀ t), y⟫) (lazyOGD K η grad x₀) :=
  (isFTRL_euclidean_iff hne hc hK hη _ _).mpr fun t => by rw [lazyOGD_def, lazyOGDState_eq]

theorem lazyOGD_mem (hne : K.Nonempty) (hc : IsComplete K) (hK : Convex ℝ K) (t : ℕ) :
    lazyOGD K η grad x₀ t ∈ K :=
  metricProjection_mem hne hc hK _

/-- **Regret of lazy projected online gradient descent.** If the gradients satisfy the subgradient
inequality `f t x + ⟪grad t x, y - x⟫ ≤ f t y` on `K`, then for every `η > 0` the regret against
every `u ∈ K` is at most `‖u - x₀‖ ^ 2 / (2 η) + η / 2 * ∑ t < T, ‖grad t (x t)‖ ^ 2`. This is the
Euclidean case of `IsFTRL.regret_le` (strong convexity `1 / η`, `L t = ‖grad t (x t)‖`). -/
theorem lazyOGD_regret_le {f : ℕ → E → ℝ} (hne : K.Nonempty) (hc : IsComplete K)
    (hK : Convex ℝ K) (hη : 0 < η)
    (hsub : ∀ t, ∀ x ∈ K, ∀ y ∈ K, f t x + ⟪grad t x, y - x⟫ ≤ f t y) {u : E} (hu : u ∈ K)
    (T : ℕ) :
    ∑ t ∈ range T, (f t (lazyOGD K η grad x₀ t) - f t u) ≤
      ‖u - x₀‖ ^ 2 / (2 * η) +
        η / 2 * ∑ t ∈ range T, ‖grad t (lazyOGD K η grad x₀ t)‖ ^ 2 := by
  set x := lazyOGD K η grad x₀
  have hψ : StrongConvexOn K η⁻¹ fun y => ‖y - x₀‖ ^ 2 / (2 * η) := by
    simpa only [div_eq_mul_inv, mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      strongConvexOn_mul_norm_sub_sq hK η⁻¹ x₀
  have hb := (isFTRL_lazyOGD (grad := grad) (x₀ := x₀) hne hc hK hη).regret_le hψ
    (inv_pos.mpr hη) (fun _ => (innerₛₗ ℝ _).convexOn hK) (L := fun t => ‖grad t (x t)‖)
    (fun t y _ => (inner_sub_right (𝕜 := ℝ) (grad t (x t)) (x t) y).symm ▸ real_inner_le_norm _ _)
    hu T
  refine (sum_le_sum fun t _ => ?_).trans (hb.trans ?_)
  · have := hsub t (x t) (lazyOGD_mem hne hc hK t) u hu
    rw [inner_sub_right] at this; linarith
  · have h0 : 0 ≤ ‖x 0 - x₀‖ ^ 2 / (2 * η) := by positivity
    have e : ∑ t ∈ range T, ‖grad t (x t)‖ ^ 2 / (2 * η⁻¹) =
        η / 2 * ∑ t ∈ range T, ‖grad t (x t)‖ ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by field_simp
    linarith

/-- **Tuned lazy projected online gradient descent**: if the gradients satisfy the subgradient
inequality `f t x + ⟪grad t x, y - x⟫ ≤ f t y` and have norm at most `G` on `K`, `‖u - x₀‖ ≤ D`
and `D, G > 0`, the constant step size `η = D / (G √T)` gives regret at most `G D √T` over
`T ≥ 1` rounds (compare the `2 G D √T` of [Hazan2022, §5.4.1], and `ogd_regret_le_fixed` for
the agile variant). -/
theorem lazyOGD_regret_le_fixed {f : ℕ → E → ℝ} (hne : K.Nonempty) (hc : IsComplete K)
    (hK : Convex ℝ K) {D G : ℝ} (hD0 : 0 < D) (hG0 : 0 < G) (hG : ∀ t, ∀ x ∈ K, ‖grad t x‖ ≤ G)
    (hsub : ∀ t, ∀ x ∈ K, ∀ y ∈ K, f t x + ⟪grad t x, y - x⟫ ≤ f t y) {u : E} (hu : u ∈ K)
    (hD : ‖u - x₀‖ ≤ D) {T : ℕ} (hT : 0 < T) :
    ∑ t ∈ range T, (f t (lazyOGD K (D / (G * √(T : ℝ))) grad x₀ t) - f t u) ≤
      G * D * √(T : ℝ) := by
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsT : 0 < √(T : ℝ) := sqrt_pos.mpr hTr
  set c := D / (G * √(T : ℝ)) with hcdef
  have hc0 : 0 < c := by positivity
  have h := lazyOGD_regret_le (x₀ := x₀) hne hc hK hc0 hsub hu T
  have hgs : ∑ t ∈ range T, ‖grad t (lazyOGD K c grad x₀ t)‖ ^ 2 ≤ T * G ^ 2 := by
    calc ∑ t ∈ range T, ‖grad t (lazyOGD K c grad x₀ t)‖ ^ 2 ≤ ∑ _t ∈ range T, G ^ 2 :=
          sum_le_sum fun t _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hG t _ (lazyOGD_mem hne hc hK t)) 2
      _ = T * G ^ 2 := by simp
  have hD2 : ‖u - x₀‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hD 2
  have e1 : ‖u - x₀‖ ^ 2 / (2 * c) ≤ G * D * √(T : ℝ) / 2 := by
    calc ‖u - x₀‖ ^ 2 / (2 * c) ≤ D ^ 2 / (2 * c) := by gcongr
      _ = G * D * √(T : ℝ) / 2 := by
          rw [hcdef]
          field_simp
  have e2 : c / 2 * (T * G ^ 2) = G * D * √(T : ℝ) / 2 := by
    calc c / 2 * (T * G ^ 2) =
          (√(T : ℝ) * √(T : ℝ)) * (D / (G * √(T : ℝ)) * G ^ 2) / 2 := by
          rw [mul_self_sqrt hTr.le, hcdef]
          ring
      _ = G * D * √(T : ℝ) / 2 := by field_simp
  linarith [mul_le_mul_of_nonneg_left hgs (show 0 ≤ c / 2 by positivity)]

end Euclidean

end Cslib.MachineLearning.OnlineLearning.OCO
