/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import CslibFrontier.Foundations.Analysis.Convex.PolyhedralKKT
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-!
# Multi-link Network Utility Maximization (`NUM`) core model and KKT theory

This module formalizes the static multi-link Network Utility Maximization (`NUM`) problem
([OzdaglarSrikant2007], §22.1, Eqs. (22.1)–(22.7), pp. 572–575; [Kelly1997]):
route incidence, link loads, route prices, the adjoint routing identity `qᵀ x = pᵀ y`, KKT
necessity (via Farkas' lemma) and sufficiency, price-taking decentralization, social-optimum
existence and uniqueness under strict concavity, and Lagrange-multiplier uniqueness under full
row rank.

## Main definitions

* `Cslib.GameTheory.NetworkUtilityModel`: multi-link network model (`route`, `capacity`, `utility`)
  with `linkLoad`, `routePrice`, `IsFeasible`, `welfare`, `IsSocialOptimum`, and `IsKKT`.

## Main results

* `Cslib.GameTheory.NetworkUtilityModel.sum_routePrice_mul_eq_sum_price_mul_linkLoad`
* `Cslib.GameTheory.NetworkUtilityModel.IsKKT.priceTaking_optimal`
* `Cslib.GameTheory.NetworkUtilityModel.IsKKT.isSocialOptimum`
* `Cslib.GameTheory.NetworkUtilityModel.IsSocialOptimum.exists_isKKT`
* `Cslib.GameTheory.NetworkUtilityModel.isSocialOptimum_iff_exists_isKKT`
* `Cslib.GameTheory.NetworkUtilityModel.exists_isKKT`
* `Cslib.GameTheory.NetworkUtilityModel.IsSocialOptimum.eq_of_strictConcaveOn`
* `Cslib.GameTheory.NetworkUtilityModel.IsKKT.price_eq_of_injective_routePrice`

## References

* [Kelly1997]
* [OzdaglarSrikant2007]
-/

public section

open Filter Matrix Set
open Cslib.ForMathlib.LinearMap (exists_kkt_of_forall_eventually_le)
open scoped Topology

namespace Cslib.GameTheory

/-- A multi-link network utility maximization (NUM) instance with sources/routes `R`, links `L`,
route incidence `route : R → Finset L`, link capacities `capacity : L → ℝ`, and source utilities
`utility : R → ℝ → ℝ` ([OzdaglarSrikant2007], §22.1, pp. 572–573; [Kelly1997]). -/
structure NetworkUtilityModel (R L : Type*) where
  /-- Set of links traversed by source `r`. -/
  route : R → Finset L
  /-- Available bandwidth capacity `c_l` of link `l`. -/
  capacity : L → ℝ
  /-- Utility function `U_r` of source `r` on `[0, ∞)`. -/
  utility : R → ℝ → ℝ

namespace NetworkUtilityModel

variable {R L : Type*} (M : NetworkUtilityModel R L)

/-- Aggregate arrival rate `y_l = ∑_{r : l ∈ r} x_r` on link `l`. -/
@[expose] def linkLoad [Fintype R] [DecidableEq L] (x : R → ℝ) (l : L) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r => l ∈ M.route r), x r

/-- Aggregate price `q_r = ∑_{l ∈ r} p_l` along route `r` ([OzdaglarSrikant2007], Eq. (22.6)). -/
@[expose] def routePrice (p : L → ℝ) (r : R) : ℝ :=
  ∑ l ∈ M.route r, p l

/-- Feasibility of a rate vector `x : R → ℝ`: `x ≥ 0` and `R x ≤ c`
([OzdaglarSrikant2007], Eqs. (22.1), (22.4)–(22.5)). -/
@[expose] def IsFeasible [Fintype R] [DecidableEq L] (x : R → ℝ) : Prop :=
  (∀ r, 0 ≤ x r) ∧ ∀ l, M.linkLoad x l ≤ M.capacity l

/-- Aggregate social welfare `∑_r U_r(x_r)` of a rate vector `x`. -/
@[expose] def welfare [Fintype R] (x : R → ℝ) : ℝ :=
  ∑ r, M.utility r (x r)

/-- A feasible rate vector `x` is socially optimal if it maximizes aggregate utility over all
feasible rate vectors ([OzdaglarSrikant2007], Eq. (22.1), p. 573). -/
@[expose] def IsSocialOptimum [Fintype R] [DecidableEq L] (x : R → ℝ) : Prop :=
  M.IsFeasible x ∧ ∀ y, M.IsFeasible y → M.welfare y ≤ M.welfare x

/-- Karush–Kuhn–Tucker (KKT) optimality conditions for multi-link network utility maximization
([OzdaglarSrikant2007], §22.1, Eqs. (22.2)–(22.5), p. 573). Each source's utility is required to be
differentiable within `[0, ∞)` at `x r`, so totalized `derivWithin = 0` values at non-differentiable
points cannot satisfy stationarity. For general utilities on `[0, ∞)` with finite right derivative
at `0`, stationarity at `x r = 0` is `U'_r(0) ≤ q_r`, reducing to Eq. (22.2) `U'_r(x r) = q_r` at
all strictly positive rates `0 < x r`. -/
structure IsKKT [Fintype R] [DecidableEq L] (x : R → ℝ) (p : L → ℝ) : Prop where
  /-- Primal feasibility: `x ≥ 0` and `R x ≤ c` (Eqs. (22.4)–(22.5)). -/
  feasible : M.IsFeasible x
  /-- Differentiability within `[0, ∞)` at `x_r` for every source `r`. -/
  differentiableWithinAt : ∀ r, DifferentiableWithinAt ℝ (M.utility r) (Ici 0) (x r)
  /-- Dual nonnegativity: `p ≥ 0` (Eq. (22.5)). -/
  price_nonneg : ∀ l, 0 ≤ p l
  /-- Complementary slackness: `p_l (y_l - c_l) = 0` for every link `l` (Eq. (22.3)). -/
  comp_slack : ∀ l, p l * (M.linkLoad x l - M.capacity l) = 0
  /-- Stationarity inequality: `U'_r(x_r) ≤ q_r` for every source `r`. -/
  deriv_le : ∀ r, derivWithin (M.utility r) (Ici 0) (x r) ≤ M.routePrice p r
  /-- Interior stationarity equality: `U'_r(x_r) = q_r` whenever `0 < x_r` (Eq. (22.2)). -/
  deriv_eq_of_pos : ∀ r, 0 < x r → derivWithin (M.utility r) (Ici 0) (x r) = M.routePrice p r

/-- Adjoint routing identity `qᵀ x = pᵀ R x = pᵀ y` ([OzdaglarSrikant2007], §22.1, p. 575). -/
theorem sum_routePrice_mul_eq_sum_price_mul_linkLoad [Fintype R] [Fintype L] [DecidableEq L]
    (p : L → ℝ) (x : R → ℝ) :
    ∑ r, M.routePrice p r * x r = ∑ l, p l * M.linkLoad x l := by
  classical
  calc ∑ r, M.routePrice p r * x r
      = ∑ r, ∑ l ∈ M.route r, p l * x r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [routePrice, Finset.sum_mul]
    _ = ∑ r, ∑ l : L, if l ∈ M.route r then p l * x r else 0 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.sum_filter]
          congr 1
          ext l
          simp
    _ = ∑ l : L, ∑ r : R, if l ∈ M.route r then p l * x r else 0 := Finset.sum_comm
    _ = ∑ l : L, ∑ r ∈ Finset.univ.filter (fun r => l ∈ M.route r), p l * x r := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_filter]
    _ = ∑ l, p l * M.linkLoad x l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [linkLoad, Finset.mul_sum]

theorem linkLoad_add [Fintype R] [DecidableEq L] (x y : R → ℝ) (l : L) :
    M.linkLoad (fun r => x r + y r) l = M.linkLoad x l + M.linkLoad y l := by
  simp only [linkLoad, Finset.sum_add_distrib]

theorem linkLoad_smul [Fintype R] [DecidableEq L] (c : ℝ) (x : R → ℝ) (l : L) :
    M.linkLoad (fun r => c * x r) l = c * M.linkLoad x l := by
  simp only [linkLoad, Finset.mul_sum]

theorem linkLoad_sub [Fintype R] [DecidableEq L] (x y : R → ℝ) (l : L) :
    M.linkLoad (fun r => x r - y r) l = M.linkLoad x l - M.linkLoad y l := by
  simp only [linkLoad, Finset.sum_sub_distrib]

theorem routePrice_sub (p q : L → ℝ) (r : R) :
    M.routePrice (fun l => p l - q l) r = M.routePrice p r - M.routePrice q r := by
  simp only [routePrice, Finset.sum_sub_distrib]

theorem routePrice_add (p q : L → ℝ) (r : R) :
    M.routePrice (fun l => p l + q l) r = M.routePrice p r + M.routePrice q r := by
  simp only [routePrice, Finset.sum_add_distrib]

theorem routePrice_smul (c : ℝ) (p : L → ℝ) (r : R) :
    M.routePrice (fun l => c * p l) r = c * M.routePrice p r := by
  simp only [routePrice, Finset.mul_sum]

/-- Difference form of the adjoint routing identity:
`(q₁ - q₂)ᵀ (x₁ - x₂) = (p₁ - p₂)ᵀ (y₁ - y₂)`. -/
theorem sum_routePrice_sub_mul_eq_sum_price_sub_mul_linkLoad [Fintype R] [Fintype L]
    [DecidableEq L] (p₁ p₂ : L → ℝ) (x₁ x₂ : R → ℝ) :
    ∑ r, (M.routePrice p₁ r - M.routePrice p₂ r) * (x₁ r - x₂ r) =
      ∑ l, (p₁ l - p₂ l) * (M.linkLoad x₁ l - M.linkLoad x₂ l) := by
  simpa only [M.routePrice_sub, M.linkLoad_sub] using
    M.sum_routePrice_mul_eq_sum_price_mul_linkLoad (fun l => p₁ l - p₂ l) (fun r => x₁ r - x₂ r)

/-- Uniform bound on `|M.linkLoad x l - svc|` for bounded nonnegative rates `x ≤ X` and service
rate `svc ∈ [0, M.capacity l]`. -/
theorem abs_linkLoad_sub_le [Fintype R] [Fintype L] [DecidableEq L]
    (hcap : ∀ l, 0 ≤ M.capacity l) {x X : R → ℝ} (hx : ∀ r, 0 ≤ x r ∧ x r ≤ X r)
    {l : L} {svc : ℝ} (hsvc : 0 ≤ svc ∧ svc ≤ M.capacity l) :
    |M.linkLoad x l - svc| ≤ (∑ r : R, X r) + ∑ l' : L, M.capacity l' := by
  have hX0 : ∀ r, 0 ≤ X r := fun r => (hx r).1.trans (hx r).2
  have hload_nn : 0 ≤ M.linkLoad x l := Finset.sum_nonneg fun r _ => (hx r).1
  have hload_le : M.linkLoad x l ≤ ∑ r : R, X r :=
    (Finset.sum_le_sum fun r _ => (hx r).2).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r _ _ => hX0 r)
  have hsvc_le : svc ≤ ∑ l' : L, M.capacity l' :=
    hsvc.2.trans (Finset.single_le_sum (fun l' _ => hcap l') (Finset.mem_univ l))
  have hsum_r_nn : 0 ≤ ∑ r : R, X r := Finset.sum_nonneg fun r _ => hX0 r
  have hsum_l_nn : 0 ≤ ∑ l' : L, M.capacity l' := Finset.sum_nonneg fun l' _ => hcap l'
  rw [abs_le]
  exact ⟨by linarith [hsvc.1], by linarith [hsvc.1]⟩

/-- **First Welfare Theorem for multi-link shadow pricing** ([OzdaglarSrikant2007], §22.1,
Eqs. (22.1), (22.3)–(22.7), pp. 573–574): if `(x, p)` is feasible with nonnegative link prices
satisfying complementary slackness and each source `r` solves its price-taking problem
`max_{t ≥ 0} (U_r(t) - q_r t)` at `x_r`, then `x` maximizes aggregate social welfare (without
assuming concavity or differentiability). -/
theorem isSocialOptimum_of_priceTaking [Fintype R] [Finite L] [DecidableEq L]
    {x : R → ℝ} {p : L → ℝ} (hx : M.IsFeasible x) (hp : ∀ l, 0 ≤ p l)
    (hcs : ∀ l, p l * (M.linkLoad x l - M.capacity l) = 0)
    (hpt : ∀ r (t : ℝ), 0 ≤ t →
      M.utility r t - M.routePrice p r * t ≤ M.utility r (x r) - M.routePrice p r * x r) :
    M.IsSocialOptimum x := by
  let : Fintype L := Fintype.ofFinite L
  refine ⟨hx, fun y hy => ?_⟩
  have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hpt r (y r) (hy.1 r)
  simp only [Finset.sum_sub_distrib] at hsum
  rw [M.sum_routePrice_mul_eq_sum_price_mul_linkLoad p y,
    M.sum_routePrice_mul_eq_sum_price_mul_linkLoad p x] at hsum
  have hcap : ∑ l, p l * M.linkLoad y l ≤ ∑ l, p l * M.linkLoad x l := by
    refine Finset.sum_le_sum fun l _ => ?_
    have h1 : p l * M.linkLoad y l ≤ p l * M.capacity l :=
      mul_le_mul_of_nonneg_left (hy.2 l) (hp l)
    have h2 : p l * M.linkLoad x l = p l * M.capacity l := by linarith [hcs l]
    linarith
  change ∑ r, M.utility r (y r) ≤ ∑ r, M.utility r (x r)
  linarith

/-- **Price-taking decentralization** ([OzdaglarSrikant2007], §22.1, Eqs. (22.6)–(22.7),
pp. 573–574): at any KKT pair `(x, p)` for concave utilities on `[0, ∞)`, each source `r` maximizes
its price-taking net utility `U_r(t) - q_r t` over `t ≥ 0` at `t = x_r`. -/
theorem IsKKT.priceTaking_optimal [Fintype R] [DecidableEq L] {M : NetworkUtilityModel R L}
    {x : R → ℝ} {p : L → ℝ} (hkkt : M.IsKKT x p)
    (hconc : ∀ r, ConcaveOn ℝ (Ici 0) (M.utility r))
    (r : R) {t : ℝ} (ht : 0 ≤ t) :
    M.utility r t - M.routePrice p r * t ≤ M.utility r (x r) - M.routePrice p r * x r := by
  have hφ : ConcaveOn ℝ (Ici 0) (fun s => M.utility r s - M.routePrice p r * s) :=
    ((hconc r).sub ((convexOn_id (convex_Ici 0)).smul
      (Finset.sum_nonneg fun l _ => hkkt.price_nonneg l))).congr fun _ _ => rfl
  exact (hφ.isMaxOn_Ici_iff (hkkt.feasible.1 r)
    ((hkkt.differentiableWithinAt r).hasDerivWithinAt.sub
      (by simpa only [mul_one] using
        ((hasDerivAt_id' (x r)).const_mul (M.routePrice p r)).hasDerivWithinAt))).2
    ⟨sub_nonpos.2 (hkkt.deriv_le r), fun hx => sub_eq_zero.2 (hkkt.deriv_eq_of_pos r hx)⟩ ht

/-- **KKT sufficiency** ([OzdaglarSrikant2007], §22.1, Eqs. (22.1)–(22.5), p. 573): every KKT pair
`(x, p)` for concave utilities on `[0, ∞)` is socially optimal. -/
theorem IsKKT.isSocialOptimum [Fintype R] [Finite L] [DecidableEq L] {M : NetworkUtilityModel R L}
    {x : R → ℝ} {p : L → ℝ} (hkkt : M.IsKKT x p)
    (hconc : ∀ r, ConcaveOn ℝ (Ici 0) (M.utility r)) :
    M.IsSocialOptimum x :=
  M.isSocialOptimum_of_priceTaking hkkt.feasible hkkt.price_nonneg hkkt.comp_slack
    fun r _ ht => hkkt.priceTaking_optimal hconc r ht

private theorem hasDerivWithinAt_comp_add_mul {u : ℝ → ℝ} {x d : ℝ}
    (hu : HasDerivWithinAt u (derivWithin u (Ici 0) x) (Ici 0) x)
    (hmaps : ∀ᶠ t in 𝓝[≥] (0 : ℝ), x + t * d ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun t => u (x + t * d))
      (derivWithin u (Ici 0) x * d) (Ici 0) 0 := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hmaps
  have hlin : HasDerivWithinAt (fun t : ℝ => x + t * d) d (Icc 0 (δ / 2)) 0 := by
    simpa only [one_mul] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const d).const_add x).hasDerivWithinAt (s := Icc 0 (δ / 2))
  have hu0 : HasDerivWithinAt u (derivWithin u (Ici 0) x) (Ici 0) (x + 0 * d) := by
    simpa only [zero_mul, add_zero] using hu
  have hmaps' : MapsTo (fun t : ℝ => x + t * d) (Icc 0 (δ / 2)) (Ici 0) := fun t ht => by
    apply hsub
    refine ⟨?_, ht.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  exact (hu0.comp 0 hlin hmaps').mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (half_pos hδ))

/-- The constraints `R x ≤ c` and `x ≥ 0` of multi-link NUM as one linear map: the link loads
`R x` followed by the negated rates `-x`, so that `M.IsFeasible x ↔ M.constraintMap x ≤ (c, 0)`. -/
private def constraintMap [Fintype R] [DecidableEq L] : (R → ℝ) →ₗ[ℝ] (L ⊕ R → ℝ) where
  toFun x := Sum.elim (M.linkLoad x) (-x)
  map_add' x y := by ext (l | r) <;> simp [linkLoad, Finset.sum_add_distrib, add_comm]
  map_smul' c x := by ext (l | r) <;> simp [linkLoad, Finset.mul_sum]

private theorem isFeasible_iff_constraintMap_le [Fintype R] [DecidableEq L] {x : R → ℝ} :
    M.IsFeasible x ↔ M.constraintMap x ≤ Sum.elim M.capacity 0 := by
  simp [IsFeasible, constraintMap, Pi.le_def, and_comm]

/-- Rate stationarity read off a multiplier identity `p ⬝ᵥ R d - ν ⬝ᵥ d = g ⬝ᵥ d` (tested on
the unit directions `d = Pi.single r 1`): with `ν ≥ 0` and `ν r * x r = 0`, `g r ≤ q_r`, with
equality when `x r > 0`. -/
theorem le_routePrice_of_forall_dotProduct [Fintype R] [Fintype L] [DecidableEq L]
    {x g ν : R → ℝ} {p : L → ℝ} (hν : ∀ r, 0 ≤ ν r) (hνx : ∀ r, ν r * x r = 0)
    (h : ∀ d, ∑ l, p l * M.linkLoad d l - ν ⬝ᵥ d = g ⬝ᵥ d) :
    (∀ r, g r ≤ M.routePrice p r) ∧ ∀ r, 0 < x r → g r = M.routePrice p r := by
  classical
  have hg : ∀ r, g r = M.routePrice p r - ν r := fun r => by
    simpa [← M.sum_routePrice_mul_eq_sum_price_mul_linkLoad, dotProduct_single, Pi.single_apply]
      using (h (Pi.single r 1)).symm
  exact ⟨fun r => by linarith [hg r, hν r], fun r hr => by
    rw [hg r, (mul_eq_zero.1 (hνx r)).resolve_right hr.ne', sub_zero]⟩

/-- Polyhedral KKT multipliers on `{x ≥ 0 | R x ≤ c}`: if every direction `d` keeping `x + t • d`
feasible for small `t ≥ 0` has `g ⬝ᵥ d ≤ 0`, then nonnegative link prices `p` exist satisfying
complementary slackness and `g_r ≤ q_r` (with equality whenever `x_r > 0`). -/
theorem exists_prices_of_forall_eventually_le [Fintype R] [Finite L] [DecidableEq L]
    {x g : R → ℝ} (hx : M.IsFeasible x)
    (h : ∀ d, (∀ᶠ t in 𝓝[≥] (0 : ℝ), M.IsFeasible (x + t • d)) → g ⬝ᵥ d ≤ 0) :
    ∃ p : L → ℝ, (∀ l, 0 ≤ p l) ∧
      (∀ l, p l * (M.linkLoad x l - M.capacity l) = 0) ∧
      (∀ r, g r ≤ M.routePrice p r) ∧
      (∀ r, 0 < x r → g r = M.routePrice p r) := by
  let : Fintype L := Fintype.ofFinite L
  obtain ⟨μ, hμ0, hcs, hμ⟩ := exists_kkt_of_forall_eventually_le M.constraintMap
    (M.isFeasible_iff_constraintMap_le.1 hx) fun d hd =>
      h d (hd.mono fun _ => M.isFeasible_iff_constraintMap_le.2)
  refine ⟨μ ∘ Sum.inl, fun l => hμ0 _, fun l => hcs (.inl l),
    M.le_routePrice_of_forall_dotProduct (fun r => hμ0 (.inr r))
      (fun r => by simpa [constraintMap] using hcs (.inr r)) fun d => ?_⟩
  simpa [constraintMap, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg] using hμ d

/-- First-order condition for welfare maximization along a direction `d` keeping the rates
nonnegative: if `x + t • d` is nonnegative and no better than `x` for small `t ≥ 0`, then the
directional derivative `∑_r U'_r(x_r) d_r` is nonpositive. -/
theorem derivWithin_dotProduct_nonpos [Fintype R] {x d : R → ℝ}
    (hdiff : ∀ r, DifferentiableWithinAt ℝ (M.utility r) (Ici 0) (x r))
    (hev : ∀ᶠ t in 𝓝[≥] (0 : ℝ),
      (∀ r, 0 ≤ (x + t • d) r) ∧ M.welfare (x + t • d) ≤ M.welfare x) :
    (fun r => derivWithin (M.utility r) (Ici 0) (x r)) ⬝ᵥ d ≤ 0 :=
  hasDerivWithinAt_nonpos_of_eventually_le
    (HasDerivWithinAt.fun_sum fun r _ => hasDerivWithinAt_comp_add_mul
      (hdiff r).hasDerivWithinAt (hev.mono fun t ht => by simpa using ht.1 r))
    (hev.mono fun t ht => by simpa [welfare] using ht.2)

/-- **KKT necessity** ([OzdaglarSrikant2007], §22.1, Eqs. (22.2)–(22.5), p. 573): every socially
optimal rate vector `x` for utilities differentiable on `[0, ∞)` admits nonnegative link Lagrange
multipliers `p` satisfying `M.IsKKT x p`. -/
theorem IsSocialOptimum.exists_isKKT [Fintype R] [Finite L] [DecidableEq L]
    {M : NetworkUtilityModel R L} {x : R → ℝ} (hopt : M.IsSocialOptimum x)
    (hdiff : ∀ r, DifferentiableOn ℝ (M.utility r) (Ici 0)) :
    ∃ p : L → ℝ, M.IsKKT x p := by
  obtain ⟨p, hp0, hcs, hle, heq⟩ := M.exists_prices_of_forall_eventually_le hopt.1 fun d hd =>
    M.derivWithin_dotProduct_nonpos (fun r => hdiff r (x r) (hopt.1.1 r))
      (hd.mono fun _ ht => ⟨ht.1, hopt.2 _ ht⟩)
  exact ⟨p, hopt.1, fun r => hdiff r (x r) (hopt.1.1 r), hp0, hcs, hle, heq⟩

/-- **KKT characterization of multi-link NUM** ([OzdaglarSrikant2007], §22.1, Eqs. (22.1)–(22.5),
p. 573): for concave utilities differentiable on `[0, ∞)`, a rate vector `x` is socially optimal
if and only if it admits nonnegative link Lagrange multipliers `p` satisfying `M.IsKKT x p`. -/
theorem isSocialOptimum_iff_exists_isKKT [Fintype R] [Finite L] [DecidableEq L]
    (hconc : ∀ r, ConcaveOn ℝ (Ici 0) (M.utility r))
    (hdiff : ∀ r, DifferentiableOn ℝ (M.utility r) (Ici 0)) {x : R → ℝ} :
    M.IsSocialOptimum x ↔ ∃ p : L → ℝ, M.IsKKT x p :=
  ⟨fun hopt => hopt.exists_isKKT hdiff, fun ⟨_, hkkt⟩ => hkkt.isSocialOptimum hconc⟩

/-- On nonempty routes with nonnegative capacities, a nonnegative rate vector within the link
capacities sends at most `∑_{l ∈ r} c_l` on each route `r`. -/
theorem le_sum_capacity_of_linkLoad_le [Fintype R] [DecidableEq L]
    (hroute : ∀ r, (M.route r).Nonempty) (hcap : ∀ l, 0 ≤ M.capacity l) {x : R → ℝ}
    (hx0 : ∀ r, 0 ≤ x r) (hload : ∀ l, M.linkLoad x l ≤ M.capacity l) (r : R) :
    x r ≤ ∑ l ∈ M.route r, M.capacity l := by
  obtain ⟨l, hl⟩ := hroute r
  have h1 : x r ≤ M.linkLoad x l :=
    Finset.single_le_sum (f := x) (fun r' _ => hx0 r')
      (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hl⟩)
  exact (h1.trans (hload l)).trans (Finset.single_le_sum (fun l' _ => hcap l') hl)

/-- Compactness of the feasible rate polytope `{x | M.IsFeasible x}` when every route is
nonempty. -/
theorem isCompact_isFeasible [Fintype R] [DecidableEq L]
    (hroute : ∀ r, (M.route r).Nonempty) :
    IsCompact {x : R → ℝ | M.IsFeasible x} := by
  by_cases hcap : ∀ l, 0 ≤ M.capacity l
  · exact (isCompact_univ_pi fun r : R => isCompact_Icc (a := (0 : ℝ))
      (b := ∑ l ∈ M.route r, M.capacity l)).of_isClosed_subset
      (by simpa only [M.isFeasible_iff_constraintMap_le] using
        isClosed_le M.constraintMap.continuous_of_finiteDimensional continuous_const)
      fun x hx r _ => ⟨hx.1 r, M.le_sum_capacity_of_linkLoad_le hroute hcap hx.1 hx.2 r⟩
  · push Not at hcap
    obtain ⟨l, hl⟩ := hcap
    have hempty : {x : R → ℝ | M.IsFeasible x} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x hx =>
      hl.not_ge ((Finset.sum_nonneg fun r _ => hx.1 r).trans (hx.2 l))
    rw [hempty]
    exact isCompact_empty

/-- Existence of a socially optimal rate allocation when every source uses at least one link, link
capacities are nonnegative, and utilities are continuous on `[0, ∞)`. -/
theorem exists_isSocialOptimum [Fintype R] [DecidableEq L]
    (hroute : ∀ r, (M.route r).Nonempty) (hcap : ∀ l, 0 ≤ M.capacity l)
    (hcont : ∀ r, ContinuousOn (M.utility r) (Ici 0)) :
    ∃ x, M.IsSocialOptimum x := by
  have hne : ({x : R → ℝ | M.IsFeasible x}).Nonempty :=
    ⟨0, fun _ => le_rfl, fun l => by simp [linkLoad, hcap l]⟩
  have hcont_w : ContinuousOn M.welfare {x : R → ℝ | M.IsFeasible x} :=
    continuousOn_finsetSum _ fun r _ =>
      (hcont r).comp (continuous_apply r).continuousOn fun x hx => hx.1 r
  obtain ⟨x, hx, hmax⟩ := (M.isCompact_isFeasible hroute).exists_isMaxOn hne hcont_w
  exact ⟨x, hx, fun y hy => hmax hy⟩

/-- Existence of a KKT optimal primal-dual pair `(x, p)` solving multi-link NUM
([OzdaglarSrikant2007], §22.1, Eqs. (22.1)–(22.5), p. 573). -/
theorem exists_isKKT [Fintype R] [Finite L] [DecidableEq L]
    (hroute : ∀ r, (M.route r).Nonempty) (hcap : ∀ l, 0 ≤ M.capacity l)
    (hdiff : ∀ r, DifferentiableOn ℝ (M.utility r) (Ici 0)) :
    ∃ x p, M.IsKKT x p ∧ M.IsSocialOptimum x := by
  obtain ⟨x, hopt⟩ := M.exists_isSocialOptimum hroute hcap fun r => (hdiff r).continuousOn
  obtain ⟨p, hkkt⟩ := hopt.exists_isKKT hdiff
  exact ⟨x, p, hkkt, hopt⟩

/-- **Uniqueness of the socially optimal rate vector** ([OzdaglarSrikant2007], §22.1, p. 573):
when every utility function is strictly concave on `[0, ∞)`, any two social optima coincide. -/
theorem IsSocialOptimum.eq_of_strictConcaveOn [Fintype R] [DecidableEq L]
    {M : NetworkUtilityModel R L} {x₁ x₂ : R → ℝ}
    (h₁ : M.IsSocialOptimum x₁) (h₂ : M.IsSocialOptimum x₂)
    (hstrict : ∀ r, StrictConcaveOn ℝ (Ici 0) (M.utility r)) :
    x₁ = x₂ := by
  by_contra hne
  obtain ⟨r₀, hr₀⟩ : ∃ r, x₁ r ≠ x₂ r := Function.ne_iff.mp hne
  let m : R → ℝ := fun r => (1 / 2 : ℝ) * x₁ r + (1 / 2 : ℝ) * x₂ r
  have hm : M.IsFeasible m := by
    refine ⟨fun r => by dsimp only [m]; linarith [h₁.1.1 r, h₂.1.1 r], fun l => ?_⟩
    have hload : M.linkLoad m l =
        (1 / 2 : ℝ) * M.linkLoad x₁ l + (1 / 2 : ℝ) * M.linkLoad x₂ l := by
      simp only [m, M.linkLoad_add, M.linkLoad_smul]
    linarith [h₁.1.2 l, h₂.1.2 l]
  have hle : ∀ r, (1 / 2 : ℝ) * M.utility r (x₁ r) + (1 / 2 : ℝ) * M.utility r (x₂ r) ≤
      M.utility r (m r) := fun r =>
    (hstrict r).concaveOn.2 (h₁.1.1 r) (h₂.1.1 r) (by norm_num) (by norm_num) (by norm_num)
  have hlt : (1 / 2 : ℝ) * M.utility r₀ (x₁ r₀) + (1 / 2 : ℝ) * M.utility r₀ (x₂ r₀) <
      M.utility r₀ (m r₀) :=
    (hstrict r₀).2 (h₁.1.1 r₀) (h₂.1.1 r₀) hr₀ (by norm_num) (by norm_num) (by norm_num)
  have hsum := Finset.sum_lt_sum (fun r _ => hle r) ⟨r₀, Finset.mem_univ r₀, hlt⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hopt1 := h₁.2 m hm
  have hopt2 := h₂.2 m hm
  change ∑ r, M.utility r (m r) ≤ ∑ r, M.utility r (x₁ r) at hopt1
  change ∑ r, M.utility r (m r) ≤ ∑ r, M.utility r (x₂ r) at hopt2
  linarith

/-- **Uniqueness of link Lagrange multipliers** ([OzdaglarSrikant2007], §22.1, p. 575): when the
routing matrix has full row rank (`Function.Injective M.routePrice`), any two KKT multiplier
vectors at a strictly positive optimal rate vector `x > 0` are equal. -/
theorem IsKKT.price_eq_of_injective_routePrice [Fintype R] [DecidableEq L]
    {M : NetworkUtilityModel R L} {x : R → ℝ} {p₁ p₂ : L → ℝ}
    (h₁ : M.IsKKT x p₁) (h₂ : M.IsKKT x p₂) (hx : ∀ r, 0 < x r)
    (hinj : Function.Injective M.routePrice) :
    p₁ = p₂ :=
  hinj <| funext fun r =>
    (h₁.deriv_eq_of_pos r (hx r)).symm.trans (h₂.deriv_eq_of_pos r (hx r))

end NetworkUtilityModel

end Cslib.GameTheory
