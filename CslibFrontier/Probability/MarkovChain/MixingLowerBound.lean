/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MarkovChain.Conductance
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bottleneck-ratio mixing time lower bound

This module proves the bottleneck-ratio (conductance) lower bound on Markov-chain mixing time from
[LevinPeres2017], Chapter 7, Section 7.2 (Theorem 7.4, printed p. 90 / PDF p. 106), together with
its general-`ε` and `Φ_* = 0` consequences:

For any finite Markov chain `P` with stationary distribution `π` (with no reversibility or
strict-positivity requirement), the `t`-step ergodic cut flow satisfies
`Q_{P^t}(A, Aᶜ) ≤ t · Q_P(A, Aᶜ)` (`IsStationary.edgeFlow_pow_compl_le`). Averaging over cuts `A`
with `0 < π(A) ≤ 1 / 2` yields `1 / 2 - t · Φ_* ≤ d(t)` whenever `π.support.Nontrivial`
(`IsStationary.half_sub_mul_conductance_le_distToStationary`), so `(1 / 2 - ε) / Φ_* ≤ t` for
`0 < Φ_*` and `t_mix(ε) ≤ t` (`IsStationary.div_conductance_le_mixingTime`), giving
`1 / (4 Φ_*) ≤ t_mix(1 / 4)` (`IsStationary.one_div_four_mul_conductance_le_mixingTime`), and
`t_mix(ε) = ⊤` for `ε < 1 / 2` when `Φ_* = 0`
(`IsStationary.mixingTime_eq_top_of_conductance_eq_zero`).

For distinguishing-statistic total-variation lower bounds ([LevinPeres2017], Section 7.3,
Proposition 7.12*, statement printed p. 94 / PDF p. 110, proof printed pp. 94-95 / PDF
pp. 110-111), see `CslibFrontier.Probability.StatisticalDistance.DistinguishingStatistic`.

## Main results

* `Cslib.Probability.MarkovChain.IsStationary.edgeFlow_pow_compl_le`
* `Cslib.Probability.MarkovChain.IsStationary.half_sub_mul_conductance_le_distToStationary`
* `Cslib.Probability.MarkovChain.IsStationary.div_conductance_le_mixingTime`
* `Cslib.Probability.MarkovChain.IsStationary.one_div_four_mul_conductance_le_mixingTime`
* `Cslib.Probability.MarkovChain.IsStationary.mixingTime_eq_top_of_conductance_eq_zero`

## References

* [D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*][LevinPeres2017], 2nd ed.,
  Section 7.2 (Theorem 7.4, printed p. 90 / PDF p. 106).
-/

public section

open scoped BigOperators ENNReal Cslib.Probability.PMF

namespace Cslib.Probability.MarkovChain

open Finset Cslib.Probability.PMF

variable {S : Type*} [Fintype S]

/-- For a stationary Markov chain `(P, π)`, the `t`-step ergodic flow across any cut `A` is at
most `t` times the one-step cut flow `Q_P(A, Aᶜ)`. No reversibility is needed. -/
theorem IsStationary.edgeFlow_pow_compl_le [DecidableEq S] {P : MarkovChain S} {π : PMF S}
    (hπ : P.IsStationary π) (A : Finset S) (t : ℕ) :
    (P ^ t).edgeFlow π A Aᶜ ≤ (t : ℝ) * P.edgeFlow π A Aᶜ := by
  induction t with
  | zero =>
    have hzero : (P ^ 0).edgeFlow π A Aᶜ = 0 := by
      rw [edgeFlow_eq_sum]
      refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
      have hne : x ≠ y := fun h => (mem_compl.mp hy) (h ▸ hx)
      rw [pow_zero, one_apply, PMF.pure_apply_of_ne x y hne.symm, ENNReal.toReal_zero, mul_zero]
    rw [hzero, Nat.cast_zero, zero_mul]
  | succ t ih =>
    have hstep : (P ^ (t + 1)).edgeFlow π A Aᶜ =
        (∑ x ∈ A, ∑ y ∈ Aᶜ, (π x).toReal *
          ∑ z ∈ A, ((P ^ t) x z).toReal * (P z y).toReal) +
        (∑ x ∈ A, ∑ y ∈ Aᶜ, (π x).toReal *
          ∑ z ∈ Aᶜ, ((P ^ t) x z).toReal * (P z y).toReal) := by
      rw [edgeFlow_eq_sum]
      simp_rw [pow_succ_apply, bind_apply_toReal, ← sum_add_sum_compl A, mul_add, sum_add_distrib]
    have hA : ∑ x ∈ A, ∑ y ∈ Aᶜ, (π x).toReal * ∑ z ∈ A, ((P ^ t) x z).toReal * (P z y).toReal ≤
        P.edgeFlow π A Aᶜ := by
      calc ∑ x ∈ A, ∑ y ∈ Aᶜ, (π x).toReal * ∑ z ∈ A, ((P ^ t) x z).toReal * (P z y).toReal
          = ∑ z ∈ A, ∑ y ∈ Aᶜ, (∑ x ∈ A, (π x).toReal * ((P ^ t) x z).toReal) * (P z y).toReal := by
            sum_ring
        _ ≤ ∑ z ∈ A, ∑ y ∈ Aᶜ, (π z).toReal * (P z y).toReal := by
            refine sum_le_sum fun z _ => sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
            calc ∑ x ∈ A, (π x).toReal * ((P ^ t) x z).toReal
                ≤ ∑ x : S, (π x).toReal * ((P ^ t) x z).toReal :=
                  sum_le_univ_sum_of_nonneg fun x =>
                    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
              _ = (π z).toReal := by
                  rw [← bind_apply_toReal π (P ^ t) z, hπ.bind_pow t]
        _ = P.edgeFlow π A Aᶜ := (edgeFlow_eq_sum P π A Aᶜ).symm
    have hAc : ∑ x ∈ A, ∑ y ∈ Aᶜ, (π x).toReal * ∑ z ∈ Aᶜ, ((P ^ t) x z).toReal * (P z y).toReal ≤
        (P ^ t).edgeFlow π A Aᶜ := by
      calc ∑ x ∈ A, ∑ y ∈ Aᶜ, (π x).toReal * ∑ z ∈ Aᶜ, ((P ^ t) x z).toReal * (P z y).toReal
          = ∑ x ∈ A, ∑ z ∈ Aᶜ, (π x).toReal * ((P ^ t) x z).toReal *
              ∑ y ∈ Aᶜ, (P z y).toReal := by
            sum_ring
        _ ≤ ∑ x ∈ A, ∑ z ∈ Aᶜ, (π x).toReal * ((P ^ t) x z).toReal := by
            refine sum_le_sum fun x _ => sum_le_sum fun z _ =>
              mul_le_of_le_one_right
                (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_
            exact (sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg).trans_eq
              (sum_toReal (P z))
        _ = (P ^ t).edgeFlow π A Aᶜ := (edgeFlow_eq_sum (P ^ t) π A Aᶜ).symm
    calc (P ^ (t + 1)).edgeFlow π A Aᶜ
        ≤ P.edgeFlow π A Aᶜ + (P ^ t).edgeFlow π A Aᶜ := hstep ▸ add_le_add hA hAc
      _ ≤ P.edgeFlow π A Aᶜ + (t : ℝ) * P.edgeFlow π A Aᶜ := add_le_add le_rfl ih
      _ = ((t + 1 : ℕ) : ℝ) * P.edgeFlow π A Aᶜ := by push_cast; ring

private theorem half_sub_mul_div_le_distToStationary [DecidableEq S]
    {P : MarkovChain S} {π : PMF S} (hπ : P.IsStationary π) {A : Finset S}
    (hpos : 0 < ∑ x ∈ A, (π x).toReal) (hle : ∑ x ∈ A, (π x).toReal ≤ 1 / 2) (t : ℕ) :
    1 / 2 - (t : ℝ) * (P.edgeFlow π A Aᶜ / ∑ x ∈ A, (π x).toReal) ≤ P.distToStationary π t := by
  let q : S → ℝ := fun x => (((P ^ t) x).toOuterMeasure ((Aᶜ : Finset S) : Set S)).toReal
  have hAne : A.Nonempty := by
    by_contra hemp
    simp only [not_nonempty_iff_eq_empty.mp hemp, sum_empty, lt_self_iff_false] at hpos
  obtain ⟨x₀, _, hx₀min⟩ := A.exists_min_image q hAne
  have hq_eq (x : S) : q x = ∑ y ∈ Aᶜ, ((P ^ t) x y).toReal := by
    simp only [q, toOuterMeasure_apply_toReal, mem_coe, sum_ite_mem, univ_inter]
  have hflow : (∑ x ∈ A, (π x).toReal) * q x₀ ≤ (t : ℝ) * P.edgeFlow π A Aᶜ := by
    calc (∑ x ∈ A, (π x).toReal) * q x₀
        = ∑ x ∈ A, (π x).toReal * q x₀ := Finset.sum_mul A _ (q x₀)
      _ ≤ ∑ x ∈ A, (π x).toReal * q x :=
          sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hx₀min x hx) ENNReal.toReal_nonneg
      _ = (P ^ t).edgeFlow π A Aᶜ := by
          simp_rw [hq_eq, mul_sum]
          rw [edgeFlow_eq_sum]
      _ ≤ (t : ℝ) * P.edgeFlow π A Aᶜ := hπ.edgeFlow_pow_compl_le A t
  have hq_le : q x₀ ≤ (t : ℝ) * (P.edgeFlow π A Aᶜ / ∑ x ∈ A, (π x).toReal) := by
    rw [← mul_div_assoc, le_div_iff₀ hpos, mul_comm]
    exact hflow
  have hπc : (π.toOuterMeasure ((Aᶜ : Finset S) : Set S)).toReal = 1 - ∑ x ∈ A, (π x).toReal := by
    have h1 := sum_add_sum_compl A fun x => (π x).toReal
    rw [sum_toReal] at h1
    simp only [toOuterMeasure_apply_toReal, mem_coe, sum_ite_mem, univ_inter]
    linarith
  have hev := abs_toOuterMeasure_toReal_sub_le_dist π ((P ^ t) x₀) ((Aᶜ : Finset S) : Set S)
  rw [dist_comm] at hev
  have hsub : (π.toOuterMeasure ((Aᶜ : Finset S) : Set S)).toReal - q x₀ ≤
      P.distToStationary π t :=
    (le_abs_self _).trans (hev.trans (P.dist_le_distToStationary π t x₀))
  rw [hπc] at hsub
  linarith

/-- **Bottleneck distance lower bound** (from the proof of [LevinPeres2017], Section 7.2,
Theorem 7.4, printed p. 90 / PDF p. 106, minimizing `1 - t · Φ(A) - π(A) ≤ d(t)` over cuts `A`
with `0 < π(A) ≤ 1 / 2`): for any finite stationary chain with `π.support.Nontrivial`,
`1 / 2 - t · Φ_* ≤ d(t)`. -/
theorem IsStationary.half_sub_mul_conductance_le_distToStationary [DecidableEq S]
    {P : MarkovChain S} {π : PMF S} (hπ : P.IsStationary π)
    (hsupp : π.support.Nontrivial) (t : ℕ) :
    1 / 2 - (t : ℝ) * P.conductance π ≤ P.distToStationary π t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · obtain ⟨a, -, b, -, hab⟩ := hsupp
    have hdisj : Disjoint (PMF.pure a).support (PMF.pure b).support := by
      simp [hab]
    have h1 : (1 : ℝ) ≤ 2 * P.distToStationary π 0 := by
      calc (1 : ℝ) = dist ((P ^ 0) a) ((P ^ 0) b) := by
            rw [pow_zero, one_apply, one_apply, dist_eq_one_of_disjoint_support hdisj]
        _ ≤ dist ((P ^ 0) a) π + dist ((P ^ 0) b) π := dist_triangle_right _ _ π
        _ ≤ 2 * P.distToStationary π 0 := by
            linarith [P.dist_le_distToStationary π 0 a, P.dist_le_distToStationary π 0 b]
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    linarith
  · have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hcond : (1 / 2 - P.distToStationary π t) / (t : ℝ) ≤ P.conductance π := by
      rw [P.le_conductance_iff hsupp]
      intro A hpos hle
      have hcut := half_sub_mul_div_le_distToStationary hπ hpos hle t
      have hdiv : (1 / 2 - P.distToStationary π t) / (t : ℝ) ≤
          P.edgeFlow π A Aᶜ / ∑ x ∈ A, (π x).toReal := by
        rw [div_le_iff₀ ht_pos, mul_comm]
        linarith
      rwa [le_div_iff₀ hpos] at hdiv
    rw [div_le_iff₀ ht_pos] at hcond
    linarith

/-- **General-`ε` bottleneck-ratio lower bound on mixing time** (library generalization derived
from `d(t) ≥ 1 - t · Φ(A) - π(A)` in the proof of [LevinPeres2017], Section 7.2, Theorem 7.4,
printed p. 90 / PDF p. 106): if `0 < Φ_*` and `t_mix(ε) ≤ t`, then `(1 / 2 - ε) / Φ_* ≤ t`. -/
theorem IsStationary.div_conductance_le_mixingTime [DecidableEq S]
    {P : MarkovChain S} {π : PMF S} (hπ : P.IsStationary π)
    (hΦ : 0 < P.conductance π) (ε : ℝ) {t : ℕ} (ht : P.mixingTime π ε ≤ t) :
    (1 / 2 - ε) / P.conductance π ≤ t := by
  have hsupp : π.support.Nontrivial := by
    rcases π.support.subsingleton_or_nontrivial with hsub | hnt
    · exact absurd (P.conductance_eq_zero_of_support_subsingleton hsub) hΦ.ne'
    · exact hnt
  have hd : P.distToStationary π t ≤ ε := (hπ.mixingTime_le_iff ε t).mp ht
  have hlb := hπ.half_sub_mul_conductance_le_distToStationary hsupp t
  rw [div_le_iff₀ hΦ]
  linarith

/-- **Bottleneck-ratio mixing time lower bound** ([LevinPeres2017], Section 7.2, Theorem 7.4,
printed p. 90 / PDF p. 106): for any finite stationary Markov chain with positive conductance
`Φ_* > 0`, every `t` with `t_mix(1 / 4) ≤ t` satisfies `1 / (4 Φ_*) ≤ t`. -/
theorem IsStationary.one_div_four_mul_conductance_le_mixingTime [DecidableEq S]
    {P : MarkovChain S} {π : PMF S} (hπ : P.IsStationary π)
    (hΦ : 0 < P.conductance π) {t : ℕ} (ht : P.mixingTime π (1 / 4) ≤ t) :
    1 / (4 * P.conductance π) ≤ t := by
  have h := hπ.div_conductance_le_mixingTime hΦ (1 / 4) ht
  rwa [show (1 / 2 - (1 / 4 : ℝ)) / P.conductance π = 1 / (4 * P.conductance π) from by
    field_simp [hΦ.ne']; norm_num] at h

/-- When `Φ_* = 0` on a stationary chain whose stationary support is nontrivial, the chain never
mixes below `1 / 2`: `t_mix(ε) = ⊤` for every `ε < 1 / 2`. -/
theorem IsStationary.mixingTime_eq_top_of_conductance_eq_zero [DecidableEq S]
    {P : MarkovChain S} {π : PMF S} (hπ : P.IsStationary π)
    (hsupp : π.support.Nontrivial) (hΦ : P.conductance π = 0)
    {ε : ℝ} (hε : ε < 1 / 2) :
    P.mixingTime π ε = ⊤ := by
  rw [P.mixingTime_eq_top_iff ε]
  intro t
  have h := hπ.half_sub_mul_conductance_le_distToStationary hsupp t
  rw [hΦ, mul_zero, sub_zero] at h
  linarith

end Cslib.Probability.MarkovChain
