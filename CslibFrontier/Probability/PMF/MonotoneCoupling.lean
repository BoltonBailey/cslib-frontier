/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF.ExactCoupling
public import CslibFrontier.Probability.StochasticDomination.Basic
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Monotone couplings on finite preorders

Stochastic domination on a finite preorder is equivalent to existence of a joint PMF with the
dominating law as second marginal and support on ordered pairs.

The proof uses separation of a compact convex hull. In the separating dual potentials `u, v`,
the score `g x = min {v y | x ≤ y}` is monotone, lies below `v`, and satisfies `c ≤ u x + g x`.
Comparison of its expectations contradicts strict separation of the prescribed marginals.

## Main results

* `exists_monotone_coupling`: stochastic domination produces an ordered joint PMF.
* `stochasticallyDominates_of_monotone_coupling`: the converse on arbitrary preorders.
-/

public section

namespace Cslib.Probability.PMF

open Finset
open scoped BigOperators

variable {α : Type*} [Preorder α]

/-- The mass vectors of stochastically ordered PMFs lie in the convex hull of ordered point
masses. -/
private theorem mem_convexHull_ordered [Finite α] [DecidableEq α] (μ ν : PMF α)
    (hdom : StochasticallyDominates ν μ) :
    ((fun x => (μ x).toReal), (fun x => (ν x).toReal)) ∈
      convexHull ℝ (Set.range (fun z : {z : α × α // z.1 ≤ z.2} =>
        ((Pi.single z.val.1 1 : α → ℝ), (Pi.single z.val.2 1 : α → ℝ)))) := by
  classical
  let := Fintype.ofFinite α
  let vertex := fun z : {z : α × α // z.1 ≤ z.2} =>
    ((Pi.single z.val.1 1 : α → ℝ), (Pi.single z.val.2 1 : α → ℝ))
  by_contra hn
  obtain ⟨L, c, hLc, hc⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (Set.range vertex))
    ((Set.finite_range vertex).isCompact_convexHull ℝ).isClosed hn
  let u := fun x => L (Pi.single x (1 : ℝ), 0)
  let v := fun x => L (0, Pi.single x (1 : ℝ))
  have huv (x y : α) (hxy : x ≤ y) : c ≤ u x + v y := by
    have he : vertex ⟨(x, y), hxy⟩ = (Pi.single x 1, 0) + (0, Pi.single y 1) := by
      ext <;> simp [vertex]
    simpa only [he, map_add] using
      (hc _ (subset_convexHull ℝ _ (Set.mem_range_self ⟨(x, y), hxy⟩))).le
  let upper := fun x : α => univ.filter (fun y => x ≤ y)
  have hne (x : α) : (upper x).Nonempty := ⟨x, mem_filter.mpr ⟨mem_univ _, le_rfl⟩⟩
  let g := fun x => (upper x).inf' (hne x) v
  have hmono : Monotone g := fun x y hxy =>
    le_inf' _ _ fun z hz => inf'_le _ (mem_filter.mpr ⟨mem_univ _, hxy.trans (mem_filter.mp hz).2⟩)
  have hug (x : α) : c ≤ u x + g x :=
    le_add_of_sub_left_le <| le_inf' _ _ fun y hy =>
      sub_le_iff_le_add'.mpr (huv x y (mem_filter.mp hy).2)
  have hmu : c ≤ (∑ x, (μ x).toReal * u x) + ∑ x, (μ x).toReal * g x := by
    simpa only [mul_add, sum_add_distrib, ← sum_mul, sum_toReal, one_mul] using
      sum_le_sum fun x (_ : x ∈ univ) =>
        mul_le_mul_of_nonneg_left (hug x) (ENNReal.toReal_nonneg (a := μ x))
  have hnu : ∑ x, (ν x).toReal * g x ≤ ∑ x, (ν x).toReal * v x :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (inf'_le _ (mem_filter.mpr ⟨mem_univ _, le_rfl⟩)) ENNReal.toReal_nonneg
  have hexpand : ((fun x => (μ x).toReal), (fun x => (ν x).toReal)) =
      (∑ x, (μ x).toReal • (Pi.single x (1 : ℝ), (0 : α → ℝ))) +
        ∑ x, (ν x).toReal • ((0 : α → ℝ), Pi.single x (1 : ℝ)) := by
    ext x <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  exact (hmu.trans (add_le_add le_rfl ((hdom.sum_toReal_mul_le hmono).trans hnu))).not_gt
    (by simpa only [hexpand, map_add, map_sum, map_smul, smul_eq_mul] using hLc)

/-- **Finite monotone coupling theorem.** Stochastic domination gives a joint PMF
with the prescribed marginals and almost-sure order, with the dominating law second. -/
theorem exists_monotone_coupling [Finite α] {μ ν : PMF α}
    (hdom : StochasticallyDominates ν μ) :
    ∃ γ : PMF (α × α), IsCoupling γ μ ν ∧
      ∀ z ∈ γ.support, z.1 ≤ z.2 := by
  classical
  let := Fintype.ofFinite α
  obtain ⟨κ, _, w, z, hw, hsum, hz, heq⟩ :=
    mem_convexHull_iff_exists_fintype.mp (mem_convexHull_ordered μ ν hdom)
  choose pair hpair using hz
  let r : PMF κ := PMF.ofFintype (fun i => ENNReal.ofReal (w i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), hsum, ENNReal.ofReal_one])
  have hmarg (f : α × α → α) (law : PMF α)
      (hcoord : (∑ i, w i • Pi.single (f (pair i).val) (1 : ℝ)) = fun x => (law x).toReal) :
      (r.map fun i => (pair i).val).map f = law := by
    refine PMF.ext fun x => ?_
    ennreal_to_real
    rw [PMF.map_comp, map_apply_toReal]
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Function.comp_apply,
      r, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw _), mul_ite, mul_zero, mul_one] using
      congrFun hcoord x
  refine ⟨r.map fun i => (pair i).val, ⟨hmarg Prod.fst μ ?_, hmarg Prod.snd ν ?_⟩,
    fun p hp => let ⟨i, _, hi⟩ := (PMF.mem_support_map_iff ..).mp hp; hi ▸ (pair i).property⟩
  · simpa only [← hpair, Prod.fst_sum, Prod.smul_fst] using congrArg Prod.fst heq
  · simpa only [← hpair, Prod.snd_sum, Prod.smul_snd] using congrArg Prod.snd heq

/-- The second marginal of a joint PMF supported on ordered pairs stochastically
dominates the first. -/
theorem stochasticallyDominates_of_monotone_coupling {μ ν : PMF α} (γ : PMF (α × α))
    (hc : IsCoupling γ μ ν)
    (horder : ∀ z ∈ γ.support, z.1 ≤ z.2) : StochasticallyDominates ν μ := fun U hU => by
  rw [← hc.1, ← hc.2, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  exact γ.toOuterMeasure_mono fun z ⟨hx, hz⟩ => hU (horder z hz) hx

end Cslib.Probability.PMF
