/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (addition to `Cslib/Probability/StatisticalDistance.lean`)

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.ToReal

/-!
# Statistical distance with public side information

Revealing a shared sample makes the joint distance exactly the average conditional distance.
Its square is bounded by the corresponding average squared distance. Statistical distance is the
probability gap on the event where one distribution exceeds the other; its relation to `CloseTo`
and to Mathlib's total variation `tvDist` is in `StatisticalDistance/TotalVariation`.
These statements reuse the upstream finite-PMF metric and its enumeration instances.

## Main results

* `Cslib.Probability.PMF.dist_filter`: conditioning costs the discarded probability.
* `Cslib.Probability.PMF.abs_sum_mul_sub_le`: bounded-score changes under statistical distance.
* `Cslib.Probability.PMF.dist_bind_pair`: exact average distance with a shared public sample.
* `Cslib.Probability.PMF.dist_bind_pair_sq_le`: the squared-distance bound used in leftover hashing.
* `Cslib.Probability.PMF.dist_bind_right_le_pair`: discarding a shared sample from paired
  mixtures cannot increase statistical distance.
* `Cslib.Probability.PMF.dist_bind_right_le`: statistical distance between two mixtures with a
  common mixing law is at most the weighted average of their conditional distances.
* `Cslib.Probability.PMF.dist_bind_right_le_of_le`: uniform distance bound across a shared
  `PMF.bind` mixing law.
* `Cslib.Probability.PMF.dist_bind_left_le`: convexity of statistical distance in `PMF.bind`.
* `Cslib.Probability.PMF.dist_bind_left_le_of_le`: uniform distance bound across a `PMF.bind`
  mixture.
* `Cslib.Probability.PMF.dist_uniformOfFintype_bool`: statistical distance from uniform on `Bool`.
* `Cslib.Probability.PMF.dist_eq_sum_filter_lt`: statistical distance as the excess on `{p > q}`.
* `Cslib.Probability.PMF.dist_eq_toOuterMeasure_toReal_sub`: the probability gap on that event.
* `Cslib.Probability.PMF.dist_eq_sum_max_sub_zero`: the same excess as a sum of positive parts.
* `Cslib.Probability.PMF.sum_min_toReal`, `Cslib.Probability.PMF.sum_max_toReal`: the overlap
  `∑ min (p a) (q a)` is `1 - δ` and `∑ max (p a) (q a)` is `1 + δ`.

## References

Adapted from Probability/StatisticalDistance.lean on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`. The metric itself remains the upstream one.
-/

public section

namespace Cslib.Probability.PMF

variable {α β : Type*}

/-- With a shared revealed input, distance is the average distance of the conditional outputs. -/
theorem dist_bind_pair [Fintype α] [Fintype β] (p : PMF α) (f g : α → PMF β) :
    dist (p.bind (fun a => (f a).map (a, ·)))
        (p.bind (fun a => (g a).map (a, ·))) =
      ∑ a, (p a).toReal * dist (f a) (g a) := by
  simp only [dist_eq, Fintype.sum_prod_type, bind_map_prodMk_apply, ENNReal.toReal_mul,
    ← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, ← Finset.mul_sum, Finset.sum_div,
    mul_div_assoc]

/-- Squared distance with a shared revealed input is at most the average squared distance. -/
theorem dist_bind_pair_sq_le [Fintype α] [Fintype β] (p : PMF α) (f g : α → PMF β) :
    dist (p.bind (fun a => (f a).map (a, ·)))
        (p.bind (fun a => (g a).map (a, ·))) ^ 2 ≤
      ∑ a, (p a).toReal * dist (f a) (g a) ^ 2 := by
  rw [dist_bind_pair]
  simpa only [sum_toReal, one_mul] using Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (f := fun a => (p a).toReal) (g := fun a => (p a).toReal * dist (f a) (g a) ^ 2)
    (fun _ _ => ENNReal.toReal_nonneg) (fun _ _ => by positivity) fun _ _ => le_of_eq (by ring)

/-- Changing the distribution changes a bounded real-valued score by at most twice its
absolute bound times statistical distance. Signed prediction scores may use `bound = 1`. -/
theorem abs_sum_mul_sub_le [Fintype α] (p q : PMF α) (score : α → ℝ)
    {bound : ℝ} (hscore : ∀ a, |score a| ≤ bound) :
    |(∑ a, (p a).toReal * score a) - ∑ a, (q a).toReal * score a| ≤
      2 * bound * dist p q := by
  rw [← Finset.sum_sub_distrib, dist_eq, ← mul_div_assoc, mul_assoc,
    mul_div_cancel_left₀ _ two_ne_zero, mul_comm, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  simpa only [← sub_mul, abs_mul] using mul_le_mul_of_nonneg_left (hscore a) (abs_nonneg _)

/-- Marginalizing the shared first draw from paired mixtures cannot increase statistical
distance. -/
theorem dist_bind_right_le_pair [Fintype α] [Fintype β] (p : PMF α) (f g : α → PMF β) :
    dist (p.bind f) (p.bind g) ≤
      dist (p.bind fun a => (f a).map (a, ·)) (p.bind fun a => (g a).map (a, ·)) := by
  simpa only [PMF.map_bind, PMF.map_comp, Prod.snd_comp_mk, PMF.map_id] using
    dist_map_le (p.bind fun a => (f a).map (a, ·)) (p.bind fun a => (g a).map (a, ·)) Prod.snd

/-- **Mixture averaging**: the statistical distance between two mixtures with a shared mixing law
`p` is at most the `p`-weighted average conditional distance. -/
theorem dist_bind_right_le [Fintype α] [Fintype β] (p : PMF α) (f g : α → PMF β) :
    dist (p.bind f) (p.bind g) ≤ ∑ a, (p a).toReal * dist (f a) (g a) :=
  (dist_bind_right_le_pair p f g).trans_eq (dist_bind_pair p f g)

/-- If two kernels `f, g : α → PMF β` are within statistical distance `δ` on every supported
outcome of `p`, then the mixtures `p.bind f` and `p.bind g` are within statistical distance
`δ`. -/
theorem dist_bind_right_le_of_le [Finite α] [Fintype β] (p : PMF α) (f g : α → PMF β)
    {δ : ℝ} (h : ∀ a ∈ p.support, dist (f a) (g a) ≤ δ) :
    dist (p.bind f) (p.bind g) ≤ δ := by
  cases nonempty_fintype α
  exact (dist_bind_right_le p f g).trans (sum_toReal_mul_le_of_support p h)

/-- Convexity of statistical distance in the first argument: the distance of a mixture `p.bind f`
from `q` is at most the `p`-weighted average distance of `f a` from `q`. -/
theorem dist_bind_left_le [Fintype α] [Fintype β] (p : PMF α) (f : α → PMF β) (q : PMF β) :
    dist (p.bind f) q ≤ ∑ a, (p a).toReal * dist (f a) q := by
  simpa only [PMF.bind_const] using dist_bind_right_le p f (fun _ => q)

/-- If every component `f a` in the support of `p` is within `δ` of `q`, so is `p.bind f`. -/
theorem dist_bind_left_le_of_le [Finite α] [Fintype β] (p : PMF α) (f : α → PMF β) (q : PMF β)
    {δ : ℝ} (h : ∀ a ∈ p.support, dist (f a) q ≤ δ) :
    dist (p.bind f) q ≤ δ := by
  simpa only [PMF.bind_const] using dist_bind_right_le_of_le p f (fun _ => q) h

/-- Statistical distance on `Bool` from the uniform distribution is the bias `|p(true) - 1 / 2|`. -/
theorem dist_uniformOfFintype_bool (p : PMF Bool) :
    dist p (uniformOfFintype Bool) = |(p true).toReal - 1 / 2| := by
  have hsum : (p true).toReal + (p false).toReal = 1 := by simpa using sum_toReal p
  simp only [dist_eq, Fintype.sum_bool, uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  rw [show (p false).toReal - 2⁻¹ = -((p true).toReal - 2⁻¹) by linarith, abs_neg]
  ring

private theorem sum_min_add_sum_max [Fintype α] (p q : PMF α) :
    ∑ a, min (p a).toReal (q a).toReal + ∑ a, max (p a).toReal (q a).toReal = 2 := by
  rw [← Finset.sum_add_distrib]
  simp only [min_add_max, Finset.sum_add_distrib, sum_toReal, one_add_one_eq_two]

/-- The overlap `∑ a, min (p a) (q a)` of two distributions is `1 - dist p q`. -/
theorem sum_min_toReal [Fintype α] (p q : PMF α) :
    ∑ a, min (p a).toReal (q a).toReal = 1 - dist p q := by
  simp only [dist_eq, ← max_sub_min_eq_abs', Finset.sum_sub_distrib]
  linarith [sum_min_add_sum_max p q]

/-- The pointwise maximum of two distributions has total mass `1 + dist p q`. -/
theorem sum_max_toReal [Fintype α] (p q : PMF α) :
    ∑ a, max (p a).toReal (q a).toReal = 1 + dist p q := by
  linarith [sum_min_add_sum_max p q, sum_min_toReal p q]

/-- The positive part of the pointwise mass difference sums to the statistical distance. -/
theorem dist_eq_sum_max_sub_zero [Fintype α] (p q : PMF α) :
    dist p q = ∑ a, max ((p a).toReal - (q a).toReal) 0 := by
  rw [← add_sub_cancel_left 1 (dist p q), ← sum_max_toReal p q, ← sum_toReal q,
    ← Finset.sum_sub_distrib]
  simp only [← max_sub_sub_right, sub_self]

/-- Conditioning on a possible event changes the distribution by exactly the probability
discarded outside that event. -/
theorem dist_filter [Fintype α] (p : PMF α) (event : Set α)
    (hevent : ∃ a ∈ event, a ∈ p.support) :
    dist p (p.filter event hevent) = (p.toOuterMeasure eventᶜ).toReal := by
  classical
  rw [dist_eq_sum_max_sub_zero, toOuterMeasure_apply_toReal]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ event
  · simp only [filter_apply_toReal, ha, ↓reduceIte, Set.mem_compl_iff, not_true_eq_false,
      max_eq_right (sub_nonpos.2 ((le_div_iff₀ ((toOuterMeasure_toReal_pos_iff p event).2 hevent)).2
        (mul_le_of_le_one_right ENNReal.toReal_nonneg (toOuterMeasure_toReal_le_one p event))))]
  · simp only [filter_apply_toReal, ha, ↓reduceIte, Set.mem_compl_iff, not_false_eq_true,
      sub_zero, max_eq_left ENNReal.toReal_nonneg]

/-- Statistical distance is the probability gap on the event where `p` exceeds `q`. -/
theorem dist_eq_sum_filter_lt [Fintype α] (p q : PMF α) :
    dist p q = ∑ a ∈ Finset.univ.filter (fun a => (q a).toReal < (p a).toReal),
      ((p a).toReal - (q a).toReal) := by
  simp only [dist_eq_sum_max_sub_zero, Finset.sum_filter, max_comm _ (0 : ℝ), max_def_lt, sub_pos]

/-- The event where `p` assigns more mass than `q` attains the statistical distance. -/
theorem dist_eq_toOuterMeasure_toReal_sub [Fintype α] (p q : PMF α) :
    dist p q =
      (p.toOuterMeasure {a | (q a).toReal < (p a).toReal}).toReal -
        (q.toOuterMeasure {a | (q a).toReal < (p a).toReal}).toReal := by
  simp only [toOuterMeasure_apply_toReal, Set.mem_ofPred_eq, ← Finset.sum_filter,
    ← Finset.sum_sub_distrib, ← dist_eq_sum_filter_lt]

end Cslib.Probability.PMF
