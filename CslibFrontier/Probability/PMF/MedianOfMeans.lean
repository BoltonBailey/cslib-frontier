/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MedianOfMeans
public import Mathlib.Analysis.SpecialFunctions.Exp

import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hoeffding Median-of-Means and Interval Median Amplification on PMFs

This module develops two Hoeffding-exponent amplification bounds on discrete probability mass
functions (`PMF α`), sharing the estimator `Cslib.Probability.medianOfMeans` from
`CslibFrontier.Probability.MedianOfMeans`:

* **Arbitrary-batch Hoeffding median-of-means** (`Cslib.Probability.PMF.pmf_medianOfMeans_le`):
  whereas `CslibFrontier.Probability.MedianOfMeans` takes `2 * r` batches and applies the binomial
  `(8 / 9) ^ r` median trick under `3 * variance p f ≤ K * ε ^ 2`, this theorem handles any batch
  count `γ : ℕ` (even or odd) and proves the Hoeffding bound
  `exp (-(γ / 2) * (1 - 2 * σ² / (ε² * β)) ^ 2)` whenever `0 < β`, `0 < ε`, and
  `2 * σ² ≤ ε² * β`.
* **General Hoeffding interval median amplification**
  (`Cslib.Probability.PMF.pmf_median_amplification_le_of_le`,
  `Cslib.Probability.PMF.pmf_median_amplification_le`): on an arbitrary outcome type `α` (without
  `[Finite α]`), if each independent draw from `p : PMF α` leaves `[a, b]` with probability at
  most `q ≤ 1 / 2` (in particular `q = 1 / 4`), the median of `ξ` i.i.d. draws leaves `[a, b]`
  with probability at most `exp (-2 * ξ * (1 / 2 - q) ^ 2)` (respectively `exp (-(ξ / 8))`).

Both bounds are library-native combinations of Hoeffding's inequality for bounded independent
indicators (`Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul`, after [Hoeffding1963], Theorem 2,
eq. (2.6)) with the median-of-means / median-amplification technique ([AlonMatiasSzegedy1999],
Theorem 2.2; [Chakrabarti2025], Section 2.4; [JerrumValiantVazirani1986]).

## Main results

- `Cslib.Probability.PMF.pmf_medianOfMeans_le`: for `0 < β`, `0 < ε`, and `2 * σ² ≤ ε² * β`,
  `Cslib.Probability.medianOfMeans f` deviates from `PMF.expect p f` by at least `ε` under
  `PMF.iid (PMF.iid p β) γ` with probability at most
  `exp (-(γ / 2) * (1 - 2 * σ² / (ε² * β)) ^ 2)`.
- `Cslib.Probability.PMF.pmf_median_amplification_le_of_le` and
  `Cslib.Probability.PMF.pmf_median_amplification_le`: if each independent draw from `p : PMF α`
  leaves `[a, b]` with probability at most `q ≤ 1 / 2` (in particular `q = 1 / 4`), the median of
  `ξ` i.i.d. draws leaves `[a, b]` with probability at most `exp (-2 * ξ * (1 / 2 - q) ^ 2)`
  (respectively `exp (-(ξ / 8))`).

## References

* [W. Hoeffding, *Probability inequalities for sums of bounded random variables*][Hoeffding1963],
  Theorem 2, eq. (2.6)
* [N. Alon, Y. Matias, M. Szegedy, *The space complexity of approximating the frequency
  moments*][AlonMatiasSzegedy1999], Theorem 2.2
* [A. Chakrabarti, *Data Stream Algorithms*][Chakrabarti2025], Section 2.4
* [M. R. Jerrum, L. G. Valiant, V. V. Vazirani, *Random generation of combinatorial structures
  from a uniform distribution*][JerrumValiantVazirani1986]
-/

public section

namespace Cslib.Probability.PMF

open scoped BigOperators

universe u

variable {α : Type u}

/-- Hoeffding reduction for majority-bad events on an arbitrary type `α`: pushing `p` forward
along `bad : α → Bool` reduces to `Bool`-valued i.i.d. trials so `[Finite α]` is not needed. If
the single-trial bad event has probability at most `q ≤ 1 / 2` and a strict majority of non-bad
trials excludes `E`, then `E` has probability at most `exp (-2 * ξ * (1 / 2 - q) ^ 2)`. -/
private theorem iid_of_half_bad_le {ξ : ℕ} (p : PMF α) (bad : α → Prop)
    [DecidablePred bad] {q : ℝ} (hfail : (p.toOuterMeasure {x | bad x}).toReal ≤ q) (hq : q ≤ 1 / 2)
    {E : Set (Fin ξ → α)}
    (hgood : ∀ ω, ξ < 2 * (Finset.univ.filter fun i : Fin ξ => ¬bad (ω i)).card → ω ∉ E) :
    ((iid p ξ).toOuterMeasure E).toReal ≤
      Real.exp (-2 * (ξ : ℝ) * (1 / 2 - q) ^ 2) := by
  let b : α → Bool := fun x => decide (bad x)
  let score (x : Bool) : ℝ := if x then 1 else 0
  have hscore_mean : ∑ x : Bool, (p.map b x).toReal * score x ≤ q := by
    rw [Fintype.sum_bool]
    simpa only [score, b, ↓reduceIte, mul_one, Bool.false_eq_true, mul_zero, add_zero,
      map_decide_apply_true] using hfail
  let Ebool : Set (Fin ξ → Bool) :=
    {v | (∑ _i : Fin ξ, ∑ x : Bool, (p.map b x).toReal * score x) +
      (Fintype.card (Fin ξ) : ℝ) * (1 / 2 - q) ≤ ∑ i : Fin ξ, score (v i)}
  have hsub : E ⊆ (fun ω i => b (ω i)) ⁻¹' Ebool := fun ω hω => by
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin ξ)))
      (fun i => bad (ω i))
    have hbad : ξ ≤ 2 * (Finset.univ.filter fun i : Fin ξ => bad (ω i)).card := by
      rw [Finset.card_univ, Fintype.card_fin] at hsplit
      by_contra hlt
      exact hgood ω (by omega) hω
    have hcard : (ξ : ℝ) ≤ 2 * ((Finset.univ.filter fun i : Fin ξ => bad (ω i)).card : ℝ) := by
      exact_mod_cast hbad
    have hsum_eq : ∑ i : Fin ξ, score (b (ω i)) =
        ((Finset.univ.filter fun i : Fin ξ => bad (ω i)).card : ℝ) := by
      simp [score, b, Finset.sum_boole]
    simp only [Ebool, Set.mem_preimage, Set.mem_ofPred_eq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hsum_eq]
    nlinarith [mul_le_mul_of_nonneg_left hscore_mean (Nat.cast_nonneg ξ)]
  calc ((iid p ξ).toOuterMeasure E).toReal
      ≤ ((iid p ξ).toOuterMeasure ((fun ω i => b (ω i)) ⁻¹' Ebool)).toReal :=
        toOuterMeasure_toReal_mono _ hsub
    _ = ((pi fun _ : Fin ξ => p.map b).toOuterMeasure Ebool).toReal := by
        rw [← iid_eq_pi, iid_map, _root_.PMF.toOuterMeasure_map_apply]
    _ ≤ Real.exp (-2 * (ξ : ℝ) * (1 / 2 - q) ^ 2) := by
        simpa only [Ebool, Fintype.card_fin] using
          pi_sum_ge_mean_add_card_mul (fun _ : Fin ξ => p.map b) (fun _ x => score x)
            (fun _ x _ => by cases x <;> simp [score]) (sub_nonneg.mpr hq)

/-- **Median-of-means concentration inequality** (Hoeffding bound for arbitrary batch count):
if `β > 0`, `ε > 0`, and `2 * σ² ≤ ε² * β`, then for any batch count `γ : ℕ`, the median-of-means
estimator `Cslib.Probability.medianOfMeans f` over `γ` independent batches of size `β` deviates
from `expect p f` by at least `ε` with probability at most
`exp (-(γ / 2) * (1 - 2 * σ² / (ε² * β)) ^ 2)`. -/
theorem pmf_medianOfMeans_le [Fintype α] {β γ : ℕ} (hβ : 0 < β) (p : PMF α) (f : α → ℝ) {ε : ℝ}
    (hε : 0 < ε) (hvar : 2 * variance p f ≤ ε ^ 2 * β) :
    ((iid (iid p β) γ).toOuterMeasure
      {ω | ε ≤ |Cslib.Probability.medianOfMeans f ω - expect p f|}).toReal ≤
        Real.exp (-((γ : ℝ) / 2) * (1 - 2 * variance p f / (ε ^ 2 * β)) ^ 2) := by
  classical
  set μ := expect p f
  let mean (u : Fin β → α) : ℝ := 𝔼 j : Fin β, f (u j)
  have hq_bad : ((iid p β).toOuterMeasure {u | ε ≤ |mean u - μ|}).toReal ≤
      variance p f / (ε ^ 2 * β) := by
    have hc := toOuterMeasure_abs_sub_expect_ge_le (iid p β) mean hε
    rwa [expect_iid_expect p hβ f, variance_iid_expect p hβ f, div_div, mul_comm (β : ℝ)] at hc
  have hq_half : variance p f / (ε ^ 2 * β) ≤ 1 / 2 :=
    (div_le_div_iff₀ (by positivity) two_pos).mpr (by linarith)
  refine (iid_of_half_bad_le (iid p β) (fun u => ε ≤ |mean u - μ|) hq_bad hq_half
      fun ω hgood hω => ?_).trans_eq (by congr 1; ring)
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun i : Fin γ => ¬ε ≤ |mean (ω i) - μ|)
    (fun i => |mean (ω i) - μ|) (Finset.card_pos.mp (by omega))
  have hle_c := Finset.card_le_card
    (t := Finset.univ.filter fun i : Fin γ => |mean (ω i) - μ| ≤ |mean (ω i₀) - μ|)
    fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmax i hi⟩
  have hmed := Cslib.abs_median_sub_le (v := fun i => mean (ω i)) (μ := μ)
    (t := |mean (ω i₀) - μ|) (by rw [Fintype.card_fin]; omega)
  exact (Finset.mem_filter.mp hi₀).2 ((Set.mem_ofPred.mp hω).trans hmed)

/-- **General Hoeffding median amplification bound**: on any outcome type `α`, if each of `ξ`
independent trials leaves `[a, b]` with probability at most `q ≤ 1 / 2`, then the median of the `ξ`
trials leaves `[a, b]` with probability at most `exp (-2 * ξ * (1 / 2 - q) ^ 2)`. -/
theorem pmf_median_amplification_le_of_le {ξ : ℕ} (p : PMF α) (f : α → ℝ) (a b : ℝ)
    {q : ℝ} (hfail : (p.toOuterMeasure {x | f x < a ∨ b < f x}).toReal ≤ q) (hq : q ≤ 1 / 2) :
    ((iid p ξ).toOuterMeasure
      {ω | Cslib.median (fun i : Fin ξ => f (ω i)) < a ∨
        b < Cslib.median (fun i : Fin ξ => f (ω i))}).toReal ≤
        Real.exp (-2 * (ξ : ℝ) * (1 / 2 - q) ^ 2) := by
  classical
  refine iid_of_half_bad_le p (fun x => f x < a ∨ b < f x) hfail hq fun ω hgood hω => ?_
  have hlo := Finset.card_le_card (t := Finset.univ.filter fun i : Fin ξ => a ≤ f (ω i))
    (s := Finset.univ.filter fun i : Fin ξ => ¬(f (ω i) < a ∨ b < f (ω i)))
    fun i hi => Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, not_lt.mp fun h => (Finset.mem_filter.mp hi).2 (.inl h)⟩
  have hhi := Finset.card_le_card (t := Finset.univ.filter fun i : Fin ξ => f (ω i) ≤ b)
    (s := Finset.univ.filter fun i : Fin ξ => ¬(f (ω i) < a ∨ b < f (ω i)))
    fun i hi => Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, not_lt.mp fun h => (Finset.mem_filter.mp hi).2 (.inr h)⟩
  have h1 := Cslib.le_median (v := fun i : Fin ξ => f (ω i)) (a := a)
    (by rw [Fintype.card_fin]; omega)
  have h2 := Cslib.median_le (v := fun i : Fin ξ => f (ω i)) (b := b)
    (by rw [Fintype.card_fin]; omega)
  rcases Set.mem_ofPred.mp hω with hlt_a | hgt_b <;> linarith

/-- **Median amplification bound**: on any outcome type `α`, if each of `ξ` independent trials
lands in `[a, b]` with probability at least `3 / 4` (failure probability at most `1 / 4`), then
the median of the `ξ` trials fails to lie in `[a, b]` with probability at most
`exp (-(ξ / 8))`. -/
theorem pmf_median_amplification_le {ξ : ℕ} (p : PMF α) (f : α → ℝ) (a b : ℝ)
    (hfail : (p.toOuterMeasure {x | f x < a ∨ b < f x}).toReal ≤ 1 / 4) :
    ((iid p ξ).toOuterMeasure
      {ω | Cslib.median (fun i : Fin ξ => f (ω i)) < a ∨
        b < Cslib.median (fun i : Fin ξ => f (ω i))}).toReal ≤
        Real.exp (-((ξ : ℝ) / 8)) :=
  (pmf_median_amplification_le_of_le p f a b hfail (by norm_num)).trans_eq (by congr 1; ring)

private example :
    ((iid (iid (PMF.uniformOfFintype Bool) 4) 3).toOuterMeasure
      {ω | (1 : ℝ) ≤ |Cslib.Probability.medianOfMeans (fun b => if b then (1 : ℝ) else 0) ω -
        expect (PMF.uniformOfFintype Bool) (fun b => if b then (1 : ℝ) else 0)|}).toReal ≤
      Real.exp (-(147 / 128 : ℝ)) ∧ Real.exp (-(147 / 128 : ℝ)) < 1 := by
  have hvar : variance (PMF.uniformOfFintype Bool) (fun b => if b then (1 : ℝ) else 0) = 1 / 4 := by
    simp [variance, expect, PMF.uniformOfFintype_apply]
    norm_num
  have h := pmf_medianOfMeans_le (γ := 3) (by decide : 0 < 4) (PMF.uniformOfFintype Bool)
    (fun b => if b then (1 : ℝ) else 0) one_pos (by rw [hvar]; norm_num)
  refine ⟨h.trans_eq (by rw [hvar]; congr 1; norm_num), Real.exp_lt_one_iff.mpr (by norm_num)⟩

end Cslib.Probability.PMF
