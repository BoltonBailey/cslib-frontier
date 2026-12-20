/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.IID
public import Cslib.Probability.StatisticalDistance
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Tactic.Linarith

/-!
# Statistical distance of independent repetitions

`k` independent draws from two distributions at statistical distance `δ` are at distance at least
`1 - 2 exp (-k δ² / 2)` (`one_sub_two_mul_exp_le_dist_iid`), a special case of the heterogeneous
finite product lower bound `one_sub_two_mul_exp_le_dist_pi`. This is the lower half of the
Direct Product Lemma of Sahai and Vadhan [SahaiVadhan2003, Lemma 3.4]; the upper half,
`dist (iid μ k) (iid ν k) ≤ k δ`, is `Cslib.Probability.PMF.dist_iid_le`.

The distinguisher counts the coordinates that fall in the event `S i` on which `p i` is more
likely than `q i`. Each coordinate lands in `S i` with probabilities differing by
`dist (p i) (q i) ≥ ε`, so the total count concentrates around its two means separated by at least
`|ι| ε`. Hoeffding's inequality for `[0, 1]` scores
(`Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul`,
`Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul`) bounds the probability that the count crosses
the midpoint threshold, under either distribution, by `exp (-|ι| ε² / 2)`.

## Main results

* `Cslib.Probability.PMF.one_sub_two_mul_exp_le_dist_pi`: heterogeneous finite-product lower bound.
* `Cslib.Probability.PMF.one_sub_two_mul_exp_le_dist_iid`: the direct-product lower bound.

## References

* [A. Sahai, S. Vadhan, *A complete problem for statistical zero knowledge*][SahaiVadhan2003]
* [W. Hoeffding, *Probability inequalities for sums of bounded random variables*][Hoeffding1963]
-/

public section

namespace Cslib.Probability.PMF

/-- **Heterogeneous direct product lower bound**: if every coordinate of two finite independent
products `pi p` and `pi q` is at statistical distance at least `ε ≥ 0`, then
`1 - 2 exp (-|ι| ε² / 2) ≤ dist (pi p) (pi q)`. -/
theorem one_sub_two_mul_exp_le_dist_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p q : ∀ i, PMF (α i)) {ε : ℝ} (hε : 0 ≤ ε)
    (hdist : ∀ i, ε ≤ dist (p i) (q i)) :
    1 - 2 * Real.exp (-(Fintype.card ι * ε ^ 2) / 2) ≤ dist (pi p) (pi q) := by
  classical
  let S (i : ι) : Set (α i) := {a | (q i a).toReal < (p i a).toReal}
  let score (i : ι) (a : α i) : ℝ := if a ∈ S i then 1 else 0
  have hscore (r : ∀ i, PMF (α i)) : ∀ i a, a ∈ (r i).support → score i a ∈ Set.Icc (0 : ℝ) 1 :=
    fun i a _ => by by_cases ha : a ∈ S i <;> simp [score, ha]
  let μp := ∑ i, ∑ a, (p i a).toReal * score i a
  let μq := ∑ i, ∑ a, (q i a).toReal * score i a
  have hgap : (Fintype.card ι : ℝ) * ε ≤ μp - μq := by
    have hcoord (i : ι) :
        (∑ a, (p i a).toReal * score i a) - (∑ a, (q i a).toReal * score i a) =
          dist (p i) (q i) := by
      rw [← toOuterMeasure_toReal_eq_sum_ite, ← toOuterMeasure_toReal_eq_sum_ite,
        ← dist_eq_toOuterMeasure_toReal_sub]
    rw [show μp - μq = ∑ i, dist (p i) (q i) by
      simp only [μp, μq, ← Finset.sum_sub_distrib, hcoord]]
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hdist i
  let E : Set (∀ i, α i) := {x | (μp + μq) / 2 ≤ ∑ i, score i (x i)}
  have hexp : -2 * (Fintype.card ι : ℝ) * (ε / 2) ^ 2 = -(Fintype.card ι * ε ^ 2) / 2 := by ring
  have hq : ((pi q).toOuterMeasure E).toReal ≤ Real.exp (-(Fintype.card ι * ε ^ 2) / 2) := by
    rw [← hexp]
    refine (toOuterMeasure_toReal_mono (pi q) fun x hx => ?_).trans
      (pi_sum_ge_mean_add_card_mul q score (hscore q) (by linarith))
    simp only [E, Set.mem_ofPred_eq] at hx ⊢
    linarith
  have hp : ((pi p).toOuterMeasure Eᶜ).toReal ≤ Real.exp (-(Fintype.card ι * ε ^ 2) / 2) := by
    rw [← hexp]
    refine (toOuterMeasure_toReal_mono (pi p) fun x hx => ?_).trans
      (pi_sum_le_mean_sub_card_mul p score (hscore p) (by linarith))
    simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx ⊢
    linarith
  linarith [toOuterMeasure_toReal_add_compl (pi p) E,
    (le_abs_self _).trans (abs_toOuterMeasure_toReal_sub_le_dist (pi p) (pi q) E)]

variable {α : Type*} [Fintype α]

/-- **Direct product lower bound** [SahaiVadhan2003, Lemma 3.4]: `k` independent draws from `μ` and
from `ν` are at statistical distance at least `1 - 2 exp (-k δ² / 2)`, where `δ = dist μ ν`.
Together with `dist_iid_le` this is the Direct Product Lemma. -/
theorem one_sub_two_mul_exp_le_dist_iid (μ ν : PMF α) (k : ℕ) :
    1 - 2 * Real.exp (-(k * dist μ ν ^ 2) / 2) ≤ dist (iid μ k) (iid ν k) := by
  rw [iid_eq_pi, iid_eq_pi]
  simpa only [Fintype.card_fin] using
    one_sub_two_mul_exp_le_dist_pi (fun _ : Fin k => μ) (fun _ => ν) dist_nonneg fun _ => le_rfl

end Cslib.Probability.PMF
