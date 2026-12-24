/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Monotone.Basic
import CslibFrontier.Foundations.Algebra.BigOperators.IteMem
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import CslibFrontier.Foundations.Data.Finset.SumAveraging
import CslibFrontier.Foundations.Data.Finset.Update
import CslibFrontier.Foundations.Topology.NonnegSumCompact
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kelly resource allocation model, simplex KKT, and competitive equilibrium

This module defines the single-resource divisible allocation model `KellyGame` and admissible
utilities `IsAdmissibleUtility` ([Johari2007], §21.2, Assumption 1, p. 545), develops shared
simplex KKT and proportional-response infrastructure, and proves the price-taking competitive
equilibrium theorems ([Johari2007], Theorem 21.1, pp. 546–547; [Kelly1997]) without requiring
measure-theoretic integration imports.

## Main definitions

* `Cslib.GameTheory.IsAdmissibleUtility`: concave, strictly increasing utilities differentiable on
  `[0, ∞)` (Assumption 1 of [Johari2007], §21.2, p. 545).
* `Cslib.GameTheory.KellyGame`: a single-resource divisible allocation instance with fields
  `capacity` and `utility`.
* `Cslib.GameTheory.KellyGame.IsFeasibleAllocation`, `welfare`, `IsSocialOptimum`: the `SYSTEM`
  problem ([Johari2007], Eqs. (21.1)–(21.3), p. 545).
* `Cslib.GameTheory.KellyGame.price`, `allocation`, `payoff`: Kelly's proportional allocation rule.
* `Cslib.GameTheory.KellyGame.IsCompetitiveEquilibrium`: price-taking competitive equilibrium
  ([Johari2007], §21.2.1, p. 546).
* `Cslib.GameTheory.KellyGame.IsNashEquilibrium`: price-anticipating Nash equilibrium
  ([RoughgardenTardos2007], Definition 17.5, p. 453; [Johari2007], §21.2.2, p. 547).
* `Cslib.GameTheory.KellyGame.twoTierLinearGame`: unit-capacity linear-utility Kelly game with a
  distinguished high-slope user and uniform remaining users.

## Main results

* `Cslib.GameTheory.IsAdmissibleUtility.continuousOn_derivWithin`: automatic `C¹` continuity of
  admissible concave utilities on `[0, ∞)`.
* `Cslib.GameTheory.KellyGame.simplex_variational_of_kkt`, `simplex_maximizer_of_kkt`,
  `simplex_maximizer_unique_of_strictConcaveOn`: shared simplex KKT variational, optimality, and
  uniqueness infrastructure.
* `Cslib.GameTheory.KellyGame.IsCompetitiveEquilibrium.isSocialOptimum`: First Welfare Theorem.
* `Cslib.GameTheory.KellyGame.exists_isCompetitiveEquilibrium`,
  `existsUnique_isCompetitiveEquilibrium_of_strictConcaveOn`: existence and uniqueness of
  price-taking competitive equilibrium ([Johari2007], Theorem 21.1; [Kelly1997]).

## References

* [Johari2007]
* [Kelly1997]
* [RoughgardenTardos2007]
-/

public section

open Filter Set
open Cslib.ForMathlib (isCompact_nonneg_sum_le)
open scoped Topology

namespace Cslib.GameTheory

/-! ### Admissible utility functions -/

/-- An admissible utility function for the divisible single-resource allocation model: concave,
strictly increasing, and differentiable within `[0, ∞)` (equivalently differentiable on `(0, ∞)`
with a finite right derivative at `0`). This formalizes Assumption 1 of [Johari2007], §21.2. -/
structure IsAdmissibleUtility (u : ℝ → ℝ) : Prop where
  /-- Concavity on `[0, ∞)`. -/
  concaveOn : ConcaveOn ℝ (Ici 0) u
  /-- Strict monotonicity on `[0, ∞)`. -/
  strictMonoOn : StrictMonoOn u (Ici 0)
  /-- Differentiability within `[0, ∞)` (including a finite right derivative at `0`). -/
  differentiableOn : DifferentiableOn ℝ u (Ici 0)

namespace IsAdmissibleUtility

theorem continuousOn {u : ℝ → ℝ} (hu : IsAdmissibleUtility u) : ContinuousOn u (Ici 0) :=
  hu.differentiableOn.continuousOn

theorem hasDerivWithinAt {u : ℝ → ℝ} (hu : IsAdmissibleUtility u) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt u (derivWithin u (Ici 0) x) (Ici 0) x :=
  (hu.differentiableOn x hx).hasDerivWithinAt

/-- First-order concavity inequality on `[0, ∞)`: `u y ≤ u x + u'(x) (y - x)`. -/
theorem le_add_derivWithin {u : ℝ → ℝ} (hu : IsAdmissibleUtility u) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    u y ≤ u x + derivWithin u (Ici 0) x * (y - x) :=
  hu.concaveOn.le_add_mul_of_hasDerivWithinAt hx hy (hu.hasDerivWithinAt hx)

/-- The marginal utility `u'` is nonincreasing on `[0, ∞)`. -/
theorem derivWithin_antitoneOn {u : ℝ → ℝ} (hu : IsAdmissibleUtility u) :
    AntitoneOn (derivWithin u (Ici 0)) (Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · nlinarith [hu.le_add_derivWithin hx hy, hu.le_add_derivWithin hy hx]

/-- Every concave, strictly increasing, differentiable function on `[0, ∞)` has strictly positive
marginal utility everywhere on `[0, ∞)`. -/
theorem derivWithin_pos {u : ℝ → ℝ} (hu : IsAdmissibleUtility u) {x : ℝ} (hx : 0 ≤ x) :
    0 < derivWithin u (Ici 0) x := by
  have hx1 : (0 : ℝ) ≤ x + 1 := by linarith
  linarith [hu.strictMonoOn hx hx1 (by linarith), hu.le_add_derivWithin hx hx1]

/-- Every admissible utility has a continuous derivative within `[0, ∞)` on `[0, ∞)` (automatic `C¹`
regularity for differentiable concave functions). -/
theorem continuousOn_derivWithin {u : ℝ → ℝ} (hu : IsAdmissibleUtility u) :
    ContinuousOn (derivWithin u (Ici 0)) (Ici 0) :=
  hu.concaveOn.continuousOn_derivWithin_Ici hu.differentiableOn

end IsAdmissibleUtility

/-! ### Kelly resource allocation model -/

/-- A single-resource divisible allocation problem with user type `ι`, total capacity `capacity`,
and utility functions `utility i : ℝ → ℝ` on `[0, ∞)` ([Johari2007], §21.2). -/
structure KellyGame (ι : Type*) where
  /-- Total divisible capacity `C` of the resource. -/
  capacity : ℝ
  /-- Utility function `U_i` of user `i` on `[0, ∞)`. -/
  utility : ι → ℝ → ℝ

namespace KellyGame

variable {ι : Type*} (G : KellyGame ι)

/-- An allocation vector `d : ι → ℝ` is feasible for `SYSTEM` if it is nonnegative and its sum
does not exceed the resource capacity `G.capacity`. -/
@[expose] def IsFeasibleAllocation [Fintype ι] (d : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ d i) ∧ ∑ i, d i ≤ G.capacity

/-- Aggregate social welfare `∑_i U_i(d_i)` of an allocation `d`. -/
@[expose] def welfare [Fintype ι] (d : ι → ℝ) : ℝ :=
  ∑ i, G.utility i (d i)

/-- A feasible allocation `d` solves `SYSTEM` if it maximizes aggregate welfare over all feasible
allocations ([Johari2007], §21.2). -/
@[expose] def IsSocialOptimum [Fintype ι] (d : ι → ℝ) : Prop :=
  G.IsFeasibleAllocation d ∧ ∀ x, G.IsFeasibleAllocation x → G.welfare x ≤ G.welfare d

/-- The market-clearing price `p(w) = (∑_j w_j) / C` induced by bid vector `w`. -/
@[expose] noncomputable def price [Fintype ι] (w : ι → ℝ) : ℝ :=
  (∑ j, w j) / G.capacity

/-- Kelly's proportional allocation rule: user `i` receives `C · w_i / (∑_j w_j)`, which equals `0`
when `∑_j w_j = 0` ([Johari2007], §21.2; [Kelly1997]). -/
@[expose] noncomputable def allocation [Fintype ι] (w : ι → ℝ) (i : ι) : ℝ :=
  G.capacity * w i / ∑ j, w j

/-- Quasilinear payoff `U_i(d_i(w)) - w_i` of user `i` in the price-anticipating Kelly game. -/
@[expose] noncomputable def payoff [Fintype ι] (w : ι → ℝ) (i : ι) : ℝ :=
  G.utility i (G.allocation w i) - w i

/-- A **price-taking competitive equilibrium** `(w, μ)` consists of nonnegative bids `w` and a
positive market-clearing price `μ = (∑_j w_j) / C` such that each user `i` maximizes
`U_i(t / μ) - t` over `t ≥ 0` at `t = w_i` ([Johari2007], §21.2, Theorem 21.1). -/
@[expose] def IsCompetitiveEquilibrium [Fintype ι] (w : ι → ℝ) (μ : ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ 0 < μ ∧ μ = G.price w ∧
    ∀ i (t : ℝ), 0 ≤ t → G.utility i (t / μ) - t ≤ G.utility i (w i / μ) - w i

/-- A **price-anticipating Nash equilibrium** `w` of a positive-capacity Kelly game
(`0 < G.capacity`) is a nonnegative bid profile from which no user can strictly improve its payoff
by unilaterally changing its bid to any `t ≥ 0` ([RoughgardenTardos2007], Definition 17.5, p. 453;
[Johari2007], §21.2, Theorem 21.2, p. 547). -/
structure IsNashEquilibrium [Fintype ι] [DecidableEq ι] (w : ι → ℝ) : Prop where
  /-- Total resource capacity is strictly positive. -/
  capacity_pos : 0 < G.capacity
  /-- Bids are nonnegative. -/
  nonneg : ∀ i, 0 ≤ w i
  /-- No unilateral deviation to any `t ≥ 0` improves user `i`'s payoff. -/
  best_response : ∀ i (t : ℝ), 0 ≤ t → G.payoff (Function.update w i t) i ≤ G.payoff w i

/-! ### Basic properties of proportional allocation -/

section Basic

variable [Fintype ι]

theorem allocation_eq_zero_of_sum_eq_zero {w : ι → ℝ} (hw : ∑ j, w j = 0) (i : ι) :
    G.allocation w i = 0 := by
  simp [allocation, hw]

theorem allocation_eq_div_price {w : ι → ℝ} (hC : G.capacity ≠ 0) (i : ι) :
    G.allocation w i = w i / G.price w := by
  simp only [allocation, price]
  by_cases hW : ∑ j, w j = 0
  · simp [hW]
  · field_simp

theorem allocation_nonneg {w : ι → ℝ} (hC : 0 ≤ G.capacity) (hw : ∀ j, 0 ≤ w j) (i : ι) :
    0 ≤ G.allocation w i :=
  div_nonneg (mul_nonneg hC (hw i)) (Finset.sum_nonneg fun j _ => hw j)

theorem sum_allocation_eq_capacity {w : ι → ℝ} (hW : ∑ j, w j ≠ 0) :
    ∑ i, G.allocation w i = G.capacity := by
  simp only [allocation]
  rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_cancel_right₀ _ hW]

theorem isFeasibleAllocation_allocation {w : ι → ℝ} (hC : 0 ≤ G.capacity) (hw : ∀ j, 0 ≤ w j) :
    G.IsFeasibleAllocation (G.allocation w) := by
  refine ⟨G.allocation_nonneg hC hw, ?_⟩
  by_cases hW : ∑ j, w j = 0
  · simp [allocation_eq_zero_of_sum_eq_zero, hW, hC]
  · rw [G.sum_allocation_eq_capacity hW]

theorem allocation_le_capacity {w : ι → ℝ} (hC : 0 ≤ G.capacity) (hw : ∀ j, 0 ≤ w j) (i : ι) :
    G.allocation w i ≤ G.capacity :=
  (Finset.single_le_sum (fun j _ => G.allocation_nonneg hC hw j) (Finset.mem_univ i)).trans
    (G.isFeasibleAllocation_allocation hC hw).2

theorem isFeasibleAllocation_le_capacity {d : ι → ℝ} (hd : G.IsFeasibleAllocation d) (i : ι) :
    d i ≤ G.capacity :=
  (Finset.single_le_sum (fun j _ => hd.1 j) (Finset.mem_univ i)).trans hd.2

end Basic

/-! ### Proportional response calculus and linear utilities -/

section PropAllocAndLinear

/-- Strict concavity of a user's single-variable allocation response `t ↦ C · t / (t + s)` on
`[0, ∞)` when other users' aggregate bid `s` is strictly positive. -/
theorem strictConcaveOn_propAlloc {C s : ℝ} (hC : 0 < C) (hs : 0 < s) :
    StrictConcaveOn ℝ (Ici (0 : ℝ)) (fun t => C * t / (t + s)) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hxs : 0 < x + s := by linarith
  have hys : 0 < y + s := by linarith
  have habs : 0 < a * x + b * y + s := by nlinarith
  simp only [smul_eq_mul]
  have hdiff :
      C * (a * x + b * y) / (a * x + b * y + s) -
        (a * (C * x / (x + s)) + b * (C * y / (y + s))) =
      C * s * a * b * (x - y) ^ 2 / ((a * x + b * y + s) * (x + s) * (y + s)) := by
    field_simp
    rw [eq_sub_of_add_eq hab]
    ring
  have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  have hpos : 0 < C * s * a * b * (x - y) ^ 2 / ((a * x + b * y + s) * (x + s) * (y + s)) := by
    positivity
  linarith

/-- Derivative of the single-variable proportional allocation response `x ↦ C * x / (x + s)` at
any `t` with `t + s ≠ 0`. -/
theorem hasDerivAt_propAlloc {C s t : ℝ} (hts : t + s ≠ 0) :
    HasDerivAt (fun x : ℝ => C * x / (x + s)) (C * s / (t + s) ^ 2) t := by
  refine (((hasDerivAt_id' t).const_mul C).div ((hasDerivAt_id' t).add_const s)
    hts).congr_deriv ?_
  ring

/-- Every positive-slope linear utility `x ↦ a * x` (`0 < a`) satisfies `IsAdmissibleUtility`. -/
theorem isAdmissibleUtility_linear {a : ℝ} (ha : 0 < a) :
    IsAdmissibleUtility (fun x => a * x) where
  concaveOn := ⟨convex_Ici 0, fun _ _ _ _ _ _ _ _ _ => by simp only [smul_eq_mul]; linarith⟩
  strictMonoOn := fun _ _ _ _ hxy => mul_lt_mul_of_pos_left hxy ha
  differentiableOn := (differentiable_id.const_mul a).differentiableOn

/-- Right-sided derivative on `[0, ∞)` of a linear function `t ↦ a * t` at `0 ≤ x`. -/
theorem derivWithin_linear {a x : ℝ} (hx : 0 ≤ x) :
    derivWithin (fun t : ℝ => a * t) (Ici 0) x = a := by
  have hd : HasDerivWithinAt (fun t : ℝ => a * t) a (Ici 0) x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul a).hasDerivWithinAt
  exact hd.derivWithin (uniqueDiffOn_Ici 0 x hx)

/-- Unit-capacity linear-utility Kelly game where distinguished user `i₀` has slope `a` and every
other user has slope `b`. -/
@[expose] def twoTierLinearGame [DecidableEq ι] (i₀ : ι) (a b : ℝ) : KellyGame ι where
  capacity := 1
  utility := fun i x => (if i = i₀ then a else b) * x

/-- Every user in `twoTierLinearGame i₀ a b` has an admissible linear utility when `0 < a` and
`0 < b`. -/
theorem twoTierLinearGame_admissible [DecidableEq ι] (i₀ : ι) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ i, IsAdmissibleUtility ((twoTierLinearGame i₀ a b).utility i) := fun i => by
  dsimp only [twoTierLinearGame]
  split_ifs
  · exact isAdmissibleUtility_linear ha
  · exact isAdmissibleUtility_linear hb

/-- Allocating the full unit capacity to the high-slope user `i₀` is socially optimal for
`twoTierLinearGame i₀ a b` with welfare `a` whenever `0 ≤ a` and `b ≤ a`. -/
theorem twoTierLinearGame_isSocialOptimum [Fintype ι] [DecidableEq ι] (i₀ : ι) {a b : ℝ}
    (ha : 0 ≤ a) (hba : b ≤ a) :
    (twoTierLinearGame i₀ a b).IsSocialOptimum (Pi.single i₀ 1) ∧
      (twoTierLinearGame i₀ a b).welfare (Pi.single i₀ 1) = a := by
  have hw : (twoTierLinearGame i₀ a b).welfare (Pi.single i₀ 1) = a := by
    rw [welfare, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      Finset.sum_eq_zero fun i hi => by
        simp [twoTierLinearGame, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]]
    simp [twoTierLinearGame]
  refine ⟨⟨⟨fun i => by by_cases hi : i = i₀ <;> simp [hi],
    by simp [twoTierLinearGame]⟩, fun x hx => ?_⟩, hw⟩
  rw [hw]
  calc (twoTierLinearGame i₀ a b).welfare x
      ≤ ∑ i, a * x i := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (by split_ifs <;> linarith) (hx.1 i)
    _ = a * ∑ i, x i := (Finset.mul_sum ..).symm
    _ ≤ a * 1 := mul_le_mul_of_nonneg_left hx.2 ha
    _ = a := mul_one a

/-- Proportional allocation of a two-tier bid vector `(v₀, v₁)` in `twoTierLinearGame i₀ a b`
with total bid `W`. -/
theorem twoTierLinearGame_allocation_twoTier [Fintype ι] [DecidableEq ι] (i₀ : ι) (a b : ℝ)
    {v₀ v₁ W : ℝ} (hsum : v₀ + ((Fintype.card ι - 1 : ℕ) : ℝ) * v₁ = W) (i : ι) :
    (twoTierLinearGame i₀ a b).allocation (fun j => if j = i₀ then v₀ else v₁) i =
      if i = i₀ then v₀ / W else v₁ / W := by
  have hW : ∑ j : ι, (if j = i₀ then v₀ else v₁) = W := by
    simpa [Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i₀⟩)] using
      (Fintype.sum_ite_mem_const ({i₀} : Finset ι) v₀ v₁).trans (by
        simpa [Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i₀⟩)] using hsum)
  rw [allocation, hW]
  dsimp only [twoTierLinearGame]
  split_ifs <;> simp

/-- Aggregate welfare of a two-tier allocation `(d₀, d₁)` in `twoTierLinearGame i₀ a b`. -/
theorem twoTierLinearGame_welfare_twoTier [Fintype ι] [DecidableEq ι] (i₀ : ι) (a b d₀ d₁ : ℝ) :
    (twoTierLinearGame i₀ a b).welfare (fun j => if j = i₀ then d₀ else d₁) =
      a * d₀ + ((Fintype.card ι - 1 : ℕ) : ℝ) * (b * d₁) := by
  have heq : (fun j : ι => (twoTierLinearGame i₀ a b).utility j (if j = i₀ then d₀ else d₁)) =
      fun j => if j ∈ ({i₀} : Finset ι) then a * d₀ else b * d₁ := funext fun j => by
    dsimp only [twoTierLinearGame]
    simp only [Finset.mem_singleton]
    split_ifs <;> rfl
  rw [welfare, heq, Fintype.sum_ite_mem_const]
  simp [Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i₀⟩)]

end PropAllocAndLinear

/-! ### Simplex optimization and shared KKT characterization -/

section SimplexKKT

variable [Fintype ι]

/-- The feasible allocation simplex `{d | G.IsFeasibleAllocation d}` is compact. -/
theorem isCompact_isFeasibleAllocation {G : KellyGame ι} :
    IsCompact {d : ι → ℝ | G.IsFeasibleAllocation d} :=
  isCompact_nonneg_sum_le G.capacity

private theorem nonempty_feasibleAllocation {G : KellyGame ι} (hC : 0 ≤ G.capacity) :
    ({d : ι → ℝ | G.IsFeasibleAllocation d}).Nonempty :=
  ⟨0, fun _ => le_rfl, by simp [hC]⟩

/-- Pairwise first-order optimality condition on the simplex: at a social optimum `d`, if user `i`
receives positive allocation `d i > 0`, shifting infinitesimal capacity from `i` to `j` cannot
improve welfare, so `dj' ≤ di'`. -/
theorem IsSocialOptimum.swap_deriv_le {G : KellyGame ι} {d : ι → ℝ} (hd : G.IsSocialOptimum d)
    {i j : ι} (hij : i ≠ j) (hdi : 0 < d i) {di' dj' : ℝ}
    (hderiv_i : HasDerivWithinAt (G.utility i) di' (Icc 0 G.capacity) (d i))
    (hderiv_j : HasDerivWithinAt (G.utility j) dj' (Icc 0 G.capacity) (d j)) :
    dj' ≤ di' := by
  classical
  set φ : ℝ → ℝ := fun t => G.utility i (d i - t) + G.utility j (d j + t)
  have hsum_ij : d i + d j ≤ G.capacity :=
    (Finset.sum_pair (f := d) hij ▸ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i, j} : Finset ι)) fun k _ _ => hd.1.1 k).trans hd.1.2
  have hφ_i : HasDerivWithinAt (fun t => G.utility i (d i - t)) (-di') (Icc 0 (d i)) 0 := by
    have hfi : HasDerivWithinAt (G.utility i) di' (Icc 0 G.capacity) (d i - 0) := by
      simpa only [sub_zero] using hderiv_i
    simpa only [Function.comp_def, mul_neg_one] using
      hfi.comp 0 (((hasDerivAt_id' (0 : ℝ)).const_sub (d i)).hasDerivWithinAt (s := Icc 0 (d i)))
        fun t ht => ⟨sub_nonneg.mpr ht.2,
          by linarith [ht.1, G.isFeasibleAllocation_le_capacity hd.1 i]⟩
  have hφ_j : HasDerivWithinAt (fun t => G.utility j (d j + t)) dj' (Icc 0 (d i)) 0 := by
    have hfj : HasDerivWithinAt (G.utility j) dj' (Icc 0 G.capacity) (d j + 0) := by
      simpa only [add_zero] using hderiv_j
    simpa only [Function.comp_def, mul_one] using
      hfj.comp 0 (((hasDerivAt_id' (0 : ℝ)).const_add (d j)).hasDerivWithinAt (s := Icc 0 (d i)))
        fun t ht => ⟨add_nonneg (hd.1.1 j) ht.1, by linarith [ht.2, hsum_ij]⟩
  have hφ_deriv : HasDerivWithinAt φ (-di' + dj') (Ici 0) 0 :=
    (hφ_i.add hφ_j).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hdi)
  have hφ_max : ∀ t ∈ Icc 0 (d i), φ t ≤ φ 0 := by
    intro t ht
    set d₁ := Function.update d i (d i - t)
    set x := Function.update d₁ j (d j + t)
    have hd₁j : d₁ j = d j := Function.update_of_ne hij.symm _ _
    have hx_feas : G.IsFeasibleAllocation x := by
      refine ⟨fun k => ?_, ?_⟩
      · rcases eq_or_ne k j with rfl | hkj
        · simp only [x, Function.update_self]
          linarith [hd.1.1 k, ht.1]
        · rcases eq_or_ne k i with rfl | hki
          · simp only [x, d₁, Function.update_of_ne hkj, Function.update_self]
            linarith [ht.2]
          · simpa only [x, d₁, Function.update_of_ne hkj, Function.update_of_ne hki] using hd.1.1 k
      · have h1 := Finset.sum_apply_update_eq_add_sub_of_mem (Finset.mem_univ j) (fun _ z => z)
          d₁ (d j + t)
        rw [hd₁j, Finset.sum_apply_update_eq_add_sub_of_mem (Finset.mem_univ i) (fun _ z => z)
          d (d i - t)] at h1
        linarith [hd.1.2]
    have hle := hd.2 x hx_feas
    have h1 := Finset.sum_apply_update_eq_add_sub_of_mem (Finset.mem_univ j) G.utility d₁ (d j + t)
    rw [hd₁j, Finset.sum_apply_update_eq_add_sub_of_mem (Finset.mem_univ i) G.utility d (d i - t)]
      at h1
    simp only [welfare, φ, sub_zero, add_zero] at hle ⊢
    linarith
  linarith [hasDerivWithinAt_nonpos_of_eventually_le hφ_deriv
    (Filter.mem_of_superset (Icc_mem_nhdsGE hdi) hφ_max)]

/-- First-order KKT necessity on the simplex: a maximizer of a separable objective differentiable
within `[0, C]` at `d` admits a common shadow price `μ`. -/
theorem simplex_kkt_of_maximizer {G : KellyGame ι}
    {f : ι → ℝ → ℝ} {f' d : ι → ℝ}
    (hd_deriv : ∀ i, HasDerivWithinAt (f i) (f' i) (Icc 0 G.capacity) (d i))
    (hd : G.IsFeasibleAllocation d)
    (hmax : ∀ x, G.IsFeasibleAllocation x → ∑ i, f i (x i) ≤ ∑ i, f i (d i)) :
    ∃ μ, (∀ i, f' i ≤ μ) ∧ (∀ i, 0 < d i → f' i = μ) := by
  have hopt : (⟨G.capacity, f⟩ : KellyGame ι).IsSocialOptimum d := ⟨hd, hmax⟩
  have hswap : ∀ i j, 0 < d i → f' j ≤ f' i := fun i j hdi => by
    by_cases hij : i = j
    · subst hij
      exact le_rfl
    · exact hopt.swap_deriv_le hij hdi (hd_deriv i) (hd_deriv j)
  by_cases hpos : ∃ i₀, 0 < d i₀
  · obtain ⟨i₀, hi₀⟩ := hpos
    exact ⟨f' i₀, fun j => hswap i₀ j hi₀,
      fun j hj => le_antisymm (hswap i₀ j hi₀) (hswap j i₀ hj)⟩
  · rcases isEmpty_or_nonempty ι with _ | _
    · exact ⟨0, isEmptyElim, isEmptyElim⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_max f'
      exact ⟨f' i₀, hi₀, fun i hi => absurd ⟨i, hi⟩ hpos⟩

/-- Variational inequality `∑_i f'_i (x_i - d_i) ≤ 0` from simplex KKT conditions. -/
theorem simplex_variational_of_kkt {G : KellyGame ι}
    {f' d : ι → ℝ} {μ : ℝ} (hμ : 0 ≤ μ) (hsum : ∑ i, d i = G.capacity)
    (hle : ∀ i, f' i ≤ μ) (heq : ∀ i, 0 < d i → f' i = μ)
    {x : ι → ℝ} (hx : G.IsFeasibleAllocation x) :
    ∑ i, f' i * (x i - d i) ≤ 0 := by
  calc ∑ i, f' i * (x i - d i)
      ≤ ∑ i, μ * (x i - d i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rcases le_or_gt (d i) 0 with hle0 | hpos
        · exact mul_le_mul_of_nonneg_right (hle i) (by linarith [hx.1 i])
        · rw [heq i hpos]
    _ = μ * (∑ i, x i - ∑ i, d i) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ (by linarith [hx.2])

/-- First-order KKT sufficiency for concave separable objectives on the feasible simplex. -/
theorem simplex_maximizer_of_kkt {G : KellyGame ι}
    {f : ι → ℝ → ℝ} {f' d : ι → ℝ}
    (hconc : ∀ i, ConcaveOn ℝ (Icc 0 G.capacity) (f i))
    (hd_deriv : ∀ i, HasDerivWithinAt (f i) (f' i) (Icc 0 G.capacity) (d i))
    (hd : G.IsFeasibleAllocation d) (hsum : ∑ i, d i = G.capacity)
    {μ : ℝ} (hμ : 0 ≤ μ) (hle : ∀ i, f' i ≤ μ) (heq : ∀ i, 0 < d i → f' i = μ)
    {x : ι → ℝ} (hx : G.IsFeasibleAllocation x) :
    ∑ i, f i (x i) ≤ ∑ i, f i (d i) := by
  have htan : ∑ i, f i (x i) ≤ ∑ i, (f i (d i) + f' i * (x i - d i)) :=
    Finset.sum_le_sum fun i _ =>
      (hconc i).le_add_mul_of_hasDerivWithinAt
        ⟨hd.1 i, G.isFeasibleAllocation_le_capacity hd i⟩
        ⟨hx.1 i, G.isFeasibleAllocation_le_capacity hx i⟩
        (hd_deriv i)
  rw [Finset.sum_add_distrib] at htan
  linarith [simplex_variational_of_kkt hμ hsum hle heq hx]

/-- Uniqueness of maximizers of strictly concave separable objectives on the feasible simplex. -/
theorem simplex_maximizer_unique_of_strictConcaveOn {G : KellyGame ι}
    {f : ι → ℝ → ℝ} (hstrict : ∀ i, StrictConcaveOn ℝ (Icc 0 G.capacity) (f i))
    {d₁ d₂ : ι → ℝ} (hd₁ : G.IsFeasibleAllocation d₁) (hd₂ : G.IsFeasibleAllocation d₂)
    (hmax₁ : ∀ x, G.IsFeasibleAllocation x → ∑ i, f i (x i) ≤ ∑ i, f i (d₁ i))
    (hmax₂ : ∀ x, G.IsFeasibleAllocation x → ∑ i, f i (x i) ≤ ∑ i, f i (d₂ i)) :
    d₁ = d₂ := by
  by_contra hne
  obtain ⟨k, hk⟩ : ∃ k, d₁ k ≠ d₂ k := Function.ne_iff.mp hne
  set m : ι → ℝ := fun i => (1 / 2 : ℝ) * d₁ i + (1 / 2 : ℝ) * d₂ i
  have hm_feas : G.IsFeasibleAllocation m := by
    refine ⟨fun i => by dsimp only [m]; linarith [hd₁.1 i, hd₂.1 i], ?_⟩
    simp only [m, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith [hd₁.2, hd₂.2]
  have hle_i : ∀ i, (1 / 2 : ℝ) * f i (d₁ i) + (1 / 2 : ℝ) * f i (d₂ i) ≤ f i (m i) := fun i =>
    (hstrict i).concaveOn.2
      ⟨hd₁.1 i, G.isFeasibleAllocation_le_capacity hd₁ i⟩
      ⟨hd₂.1 i, G.isFeasibleAllocation_le_capacity hd₂ i⟩
      (by norm_num) (by norm_num) (by norm_num)
  have hlt_k : (1 / 2 : ℝ) * f k (d₁ k) + (1 / 2 : ℝ) * f k (d₂ k) < f k (m k) :=
    (hstrict k).2
      ⟨hd₁.1 k, G.isFeasibleAllocation_le_capacity hd₁ k⟩
      ⟨hd₂.1 k, G.isFeasibleAllocation_le_capacity hd₂ k⟩
      hk (by norm_num) (by norm_num) (by norm_num)
  have hsum_lt :
      ∑ i, ((1 / 2 : ℝ) * f i (d₁ i) + (1 / 2 : ℝ) * f i (d₂ i)) < ∑ i, f i (m i) :=
    Finset.sum_lt_sum (fun i _ => hle_i i) ⟨k, Finset.mem_univ k, hlt_k⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_lt
  linarith [hmax₁ m hm_feas, hmax₂ m hm_feas]

end SimplexKKT

/-! ### Price-taking competitive equilibrium (Theorem 21.1) -/

section CompetitiveEquilibrium

variable [Fintype ι]

/-- **First Welfare Theorem for Kelly's mechanism** ([Johari2007], §21.2, Theorem 21.1;
[Kelly1997]): every price-taking competitive equilibrium `(w, μ)` induces a socially optimal
allocation `G.allocation w` (without assuming concavity or differentiability). -/
theorem IsCompetitiveEquilibrium.isSocialOptimum {G : KellyGame ι} (hC : 0 < G.capacity)
    {w : ι → ℝ} {μ : ℝ} (hce : G.IsCompetitiveEquilibrium w μ) :
    G.IsSocialOptimum (G.allocation w) := by
  obtain ⟨hw, hμ, hprice, hopt⟩ := hce
  have hsum_w : ∑ j, w j = μ * G.capacity := by
    rw [hprice, price, div_mul_cancel₀ _ hC.ne']
  have halloc : ∀ i, G.allocation w i = w i / μ := fun i => by
    rw [G.allocation_eq_div_price hC.ne', ← hprice]
  refine ⟨G.isFeasibleAllocation_allocation hC.le hw, fun x hx => ?_⟩
  have hsum_ineq := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => by
    simpa only [mul_div_cancel_left₀ _ hμ.ne', ← halloc i] using
      hopt i (μ * x i) (mul_nonneg hμ.le (hx.1 i))
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_ineq
  have hcap : μ * ∑ i, x i ≤ ∑ i, w i := hsum_w ▸ mul_le_mul_of_nonneg_left hx.2 hμ.le
  change ∑ i, G.utility i (x i) ≤ ∑ i, G.utility i (G.allocation w i)
  linarith

/-- Every social optimum for strictly increasing utilities exhausts the resource capacity. -/
theorem IsSocialOptimum.sum_eq_capacity [Nonempty ι] {G : KellyGame ι}
    (hmono : ∀ i, StrictMonoOn (G.utility i) (Icc 0 G.capacity))
    {d : ι → ℝ} (hd : G.IsSocialOptimum d) :
    ∑ i, d i = G.capacity := by
  classical
  refine le_antisymm hd.1.2 (not_lt.mp fun hlt => ?_)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set δ := G.capacity - ∑ i, d i
  set x := Function.update d i₀ (d i₀ + δ)
  have hx_feas : G.IsFeasibleAllocation x := by
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : i = i₀
      · subst hi
        simp only [x, Function.update_self]
        linarith [hd.1.1 i]
      · simp only [x, Function.update_of_ne hi]
        exact hd.1.1 i
    · linarith [Finset.sum_apply_update_eq_add_sub_of_mem (Finset.mem_univ i₀) (fun _ t => t) d
        (d i₀ + δ)]
  have hdi₀ : d i₀ ∈ Icc 0 G.capacity := ⟨hd.1.1 i₀, G.isFeasibleAllocation_le_capacity hd.1 i₀⟩
  have hxi₀ : d i₀ + δ ∈ Icc 0 G.capacity :=
    ⟨by linarith [hd.1.1 i₀],
      by linarith [Finset.add_sum_erase Finset.univ d (Finset.mem_univ i₀),
        Finset.sum_nonneg (s := Finset.univ.erase i₀) fun j _ => hd.1.1 j]⟩
  have hle := hd.2 x hx_feas
  rw [welfare, welfare, Finset.sum_apply_update_eq_add_sub_of_mem (Finset.mem_univ i₀) G.utility d
    (d i₀ + δ)] at hle
  linarith [hmono i₀ hdi₀ hxi₀ (lt_add_of_pos_right (d i₀) (sub_pos.mpr hlt))]

/-- First-order KKT characterization of `SYSTEM` optima for admissible utilities. -/
theorem isSocialOptimum_iff_kkt [Nonempty ι] {G : KellyGame ι} (hC : 0 < G.capacity)
    (hU : ∀ i, IsAdmissibleUtility (G.utility i)) {d : ι → ℝ} :
    G.IsSocialOptimum d ↔
      G.IsFeasibleAllocation d ∧ ∑ i, d i = G.capacity ∧
        ∃ μ, 0 < μ ∧
          (∀ i, derivWithin (G.utility i) (Ici 0) (d i) ≤ μ) ∧
          (∀ i, 0 < d i → derivWithin (G.utility i) (Ici 0) (d i) = μ) := by
  have _ := hC
  constructor
  · intro hopt
    have hsum := hopt.sum_eq_capacity fun i => (hU i).strictMonoOn.mono fun _ hz => hz.1
    obtain ⟨μ, hle, heq⟩ := simplex_kkt_of_maximizer
      (fun i => ((hU i).hasDerivWithinAt (hopt.1.1 i)).mono Icc_subset_Ici_self) hopt.1 hopt.2
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨hopt.1, hsum, μ, ((hU i₀).derivWithin_pos (hopt.1.1 i₀)).trans_le (hle i₀), hle, heq⟩
  · rintro ⟨hd, hsum, μ, hμ, hle, heq⟩
    refine ⟨hd, fun x hx => simplex_maximizer_of_kkt
      (fun i => (hU i).concaveOn.subset Icc_subset_Ici_self (convex_Icc 0 G.capacity))
      (fun i => ((hU i).hasDerivWithinAt (hd.1 i)).mono Icc_subset_Ici_self)
      hd hsum hμ.le hle heq hx⟩

/-- Existence of a socially optimal allocation for `SYSTEM` with positive capacity and continuous
utilities on `[0, C]`. -/
theorem exists_isSocialOptimum {G : KellyGame ι} (hC : 0 ≤ G.capacity)
    (hcont : ∀ i, ContinuousOn (G.utility i) (Icc 0 G.capacity)) :
    ∃ d, G.IsSocialOptimum d := by
  obtain ⟨d, hd, hmax⟩ := isCompact_isFeasibleAllocation.exists_isMaxOn
    (nonempty_feasibleAllocation hC) <| continuousOn_finsetSum _ fun i _ =>
      (hcont i).comp (continuous_apply i).continuousOn fun d hd =>
        ⟨hd.1 i, G.isFeasibleAllocation_le_capacity hd i⟩
  exact ⟨d, hd, fun x hx => hmax hx⟩

/-- Existence and uniqueness of the socially optimal allocation for `SYSTEM` with strictly concave
continuous utilities on `[0, C]`. -/
theorem existsUnique_isSocialOptimum_of_strictConcaveOn {G : KellyGame ι} (hC : 0 ≤ G.capacity)
    (hcont : ∀ i, ContinuousOn (G.utility i) (Icc 0 G.capacity))
    (hstrict : ∀ i, StrictConcaveOn ℝ (Icc 0 G.capacity) (G.utility i)) :
    ∃! d, G.IsSocialOptimum d := by
  obtain ⟨d, hd⟩ := exists_isSocialOptimum hC hcont
  exact ⟨d, hd, fun d' hd' =>
    simplex_maximizer_unique_of_strictConcaveOn hstrict hd'.1 hd.1 hd'.2 hd.2⟩

/-- **Existence of Kelly competitive equilibrium** ([Johari2007], §21.2, Theorem 21.1;
[Kelly1997]): for `Nonempty ι`, positive capacity `G.capacity`, and admissible utilities, there
exists a competitive equilibrium `(w, μ)`, and its allocation `G.allocation w` solves `SYSTEM`. -/
theorem exists_isCompetitiveEquilibrium [Nonempty ι] {G : KellyGame ι} (hC : 0 < G.capacity)
    (hU : ∀ i, IsAdmissibleUtility (G.utility i)) :
    ∃ w μ, G.IsCompetitiveEquilibrium w μ ∧ G.IsSocialOptimum (G.allocation w) := by
  obtain ⟨d, hopt⟩ := G.exists_isSocialOptimum hC.le fun i =>
    (hU i).continuousOn.mono fun _ hz => hz.1
  obtain ⟨hd, hsum, μ, hμ, hle, heq⟩ := (isSocialOptimum_iff_kkt hC hU).mp hopt
  set w : ι → ℝ := fun i => μ * d i
  have hw : ∀ i, 0 ≤ w i := fun i => mul_nonneg hμ.le (hd.1 i)
  have hprice : μ = G.price w := by
    simp only [price, w, ← Finset.mul_sum, hsum, mul_div_cancel_right₀ _ hC.ne']
  have hce : G.IsCompetitiveEquilibrium w μ := by
    refine ⟨hw, hμ, hprice, fun i t ht => ?_⟩
    dsimp only [w]
    rw [mul_div_cancel_left₀ (d i) hμ.ne']
    have htan := (hU i).le_add_derivWithin (hd.1 i) (div_nonneg ht hμ.le)
    have hprod : (derivWithin (G.utility i) (Ici 0) (d i) - μ) * (t / μ - d i) ≤ 0 := by
      rcases eq_or_lt_of_le (hd.1 i) with h0 | hpos
      · rw [← h0, sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h0 ▸ hle i)) (div_nonneg ht hμ.le)
      · rw [heq i hpos, sub_self, zero_mul]
    nlinarith [mul_div_cancel₀ t hμ.ne']
  exact ⟨w, μ, hce, hce.isSocialOptimum hC⟩

/-- When utilities are also strictly concave on `[0, ∞)`, the competitive equilibrium `(w, μ)` is
unique. -/
theorem existsUnique_isCompetitiveEquilibrium_of_strictConcaveOn [Nonempty ι] {G : KellyGame ι}
    (hC : 0 < G.capacity) (hU : ∀ i, IsAdmissibleUtility (G.utility i))
    (hstrict : ∀ i, StrictConcaveOn ℝ (Ici 0) (G.utility i)) :
    ∃! p : (ι → ℝ) × ℝ, G.IsCompetitiveEquilibrium p.1 p.2 := by
  obtain ⟨w, μ, hce, _⟩ := exists_isCompetitiveEquilibrium hC hU
  refine ⟨(w, μ), hce, ?_⟩
  rintro ⟨w', μ'⟩ hce'
  have hopt := hce.isSocialOptimum hC
  have hopt' := hce'.isSocialOptimum hC
  have hd_eq : G.allocation w' = G.allocation w :=
    simplex_maximizer_unique_of_strictConcaveOn
      (fun i => (hstrict i).subset (fun _ hz => hz.1) (convex_Icc 0 G.capacity))
      hopt'.1 hopt.1 hopt'.2 hopt.2
  have hprice_eq : μ' = μ := by
    have hsum_d : ∑ i, G.allocation w i = G.capacity :=
      G.sum_allocation_eq_capacity fun h0 =>
        hce.2.1.ne' (by rw [hce.2.2.1]; simp only [price, h0, zero_div])
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_pos_of_sum_pos (s := Finset.univ)
      (f := G.allocation w) (hsum_d.symm ▸ hC)
    have hderiv_eq : ∀ (wb : ι → ℝ) (mb : ℝ), G.IsCompetitiveEquilibrium wb mb →
        0 < G.allocation wb i₀ → derivWithin (G.utility i₀) (Ici 0) (G.allocation wb i₀) = mb := by
      intro wb mb hceb hpos
      have halloc_i : G.allocation wb i₀ = wb i₀ / mb := by
        rw [G.allocation_eq_div_price hC.ne', ← hceb.2.2.1]
      have hwi_pos : 0 < wb i₀ := (div_pos_iff_of_pos_right hceb.2.1).mp (halloc_i ▸ hpos)
      have hmax : IsLocalMax (fun t => G.utility i₀ (t / mb) - t) (wb i₀) := by
        filter_upwards [Ioi_mem_nhds hwi_pos] with t ht
        exact hceb.2.2.2 i₀ t ht.le
      have hda := ((hU i₀).hasDerivWithinAt (div_nonneg hwi_pos.le hceb.2.1.le)).hasDerivAt
        (Ici_mem_nhds (div_pos hwi_pos hceb.2.1))
      have hzero := hmax.hasDerivAt_eq_zero
        ((hda.comp (wb i₀) ((hasDerivAt_id' (wb i₀)).div_const mb)).sub (hasDerivAt_id' (wb i₀)))
      rw [halloc_i]
      have hmbne : mb ≠ 0 := hceb.2.1.ne'
      field_simp at hzero
      linarith
    exact (hderiv_eq w' μ' hce' (hd_eq.symm ▸ hi₀)).symm.trans (hd_eq.symm ▸ hderiv_eq w μ hce hi₀)
  ext i
  · have hi := congrFun hd_eq i
    rw [G.allocation_eq_div_price hC.ne', G.allocation_eq_div_price hC.ne',
      ← hce.2.2.1, ← hce'.2.2.1, hprice_eq] at hi
    exact (div_left_inj₀ hce.2.1.ne').mp hi
  · exact hprice_eq

end CompetitiveEquilibrium

end KellyGame

end Cslib.GameTheory
