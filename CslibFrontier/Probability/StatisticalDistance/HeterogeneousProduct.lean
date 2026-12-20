/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.Markov
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.StatisticalDistance.DirectProduct
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Probability.StatisticalDistance.OptimalCoupling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Heterogeneous Product, Mixture, and Conditioning Bounds for Statistical Distance

This module proves quantitative lower bounds and conditioning stability estimates for statistical
distance (`dist` on finite `PMF`s, taking values in `[0, 1]`):

## Main results

* `Cslib.Probability.PMF.dist_eq_sSup_event` and
  `Cslib.Probability.PMF.dist_eq_sInf_coupling`: event-supremum and
  optimal-coupling variational formulas for statistical distance.
* `Cslib.Probability.PMF.prob_eq_le_one_sub_dist`: agreement probability
  upper bound `Pr[X = Y] ≤ 1 - dist P Q` for any coupling.
* `Cslib.Probability.PMF.dist_product_lower_bound`: heterogeneous
  product polarization lower bound `dist P W ≥ 1 - 2 * exp (-(ε ^ 2 * |B| / 2))` when the
  marginals on a subset `B` of coordinates are independent products with coordinatewise distance
  at least `ε`.
* `Cslib.Probability.PMF.dist_mixture_of_dist_or_expect`: lower bound on
  the distance between a mixture `w.bind P` and a target distribution `Q` when each mixture
  component is either close to maximal distance from `Q` or separated in expectation by a bounded
  test function.
* `Cslib.Probability.PMF.dist_filter_le`: conditioning stability of
  statistical distance under restricting to an event `E`,
  `dist (P.filter E hP) (Q.filter E hQ) ≤ dist P Q / Q(E)`.
-/

public section

namespace Cslib.Probability.PMF

open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-- Event-supremum variational characterization of statistical distance. -/
theorem dist_eq_sSup_event {α : Type*} [Fintype α] (P Q : PMF α) :
    dist P Q =
      sSup (Set.range fun E : Set α ↦
        (P.toOuterMeasure E).toReal - (Q.toOuterMeasure E).toReal) := by
  symm
  refine IsGreatest.csSup_eq ⟨⟨_, (dist_eq_toOuterMeasure_toReal_sub P Q).symm⟩, ?_⟩
  rintro _ ⟨E, rfl⟩
  exact (le_abs_self _).trans (abs_toOuterMeasure_toReal_sub_le_dist P Q E)

/-- Optimal-coupling variational characterization of statistical distance. -/
theorem dist_eq_sInf_coupling {α : Type*} [Fintype α] (P Q : PMF α) :
    dist P Q =
      sInf {r : ℝ | ∃ ω : PMF (α × α), ω.map Prod.fst = P ∧ ω.map Prod.snd = Q ∧
        r = (ω.toOuterMeasure {p | p.1 ≠ p.2}).toReal} := by
  obtain ⟨ω₀, h1, h2, h3⟩ := exists_coupling_toReal_eq_dist P Q
  symm
  refine IsLeast.csInf_eq ⟨⟨ω₀, h1, h2, h3.symm⟩, ?_⟩
  rintro _ ⟨ω, hfst, hsnd, rfl⟩
  exact CoupledWithin.dist_le ⟨ω, hfst, hsnd, le_rfl⟩ (toOuterMeasure_ne_top _ _)

/-- For any coupling `(X, Y)` with marginals `P` and `Q`, `Pr[X = Y] ≤ 1 - dist P Q`. -/
theorem prob_eq_le_one_sub_dist {α : Type*} [Fintype α] {P Q : PMF α}
    (ω : PMF (α × α)) (hfst : ω.map Prod.fst = P) (hsnd : ω.map Prod.snd = Q) :
    (ω.toOuterMeasure {p : α × α | p.1 = p.2}).toReal ≤ 1 - dist P Q := by
  have hdist : dist P Q ≤ (ω.toOuterMeasure {p | p.1 = p.2}ᶜ).toReal :=
    CoupledWithin.dist_le ⟨ω, hfst, hsnd, le_rfl⟩ (toOuterMeasure_ne_top _ _)
  linarith [toOuterMeasure_toReal_compl ω {p : α × α | p.1 = p.2}]

/-- Heterogeneous product lower bound for statistical distance: if the marginals of `P` and `W`
on a coordinate subset `B` are independent products whose coordinate marginals are all at distance
at least `ε ≥ 0`, then `dist P W ≥ 1 - 2 * exp (-(ε ^ 2 * |B| / 2))`. -/
theorem dist_product_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (P W : PMF (∀ i, α i)) (B : Finset ι)
    (pB wB : ∀ i : B, PMF (α i))
    (hP : P.map (fun x (i : B) ↦ x i) = pi pB)
    (hW : W.map (fun x (i : B) ↦ x i) = pi wB)
    {ε : ℝ} (hε : 0 ≤ ε) (hdist : ∀ i : B, ε ≤ dist (pB i) (wB i)) :
    1 - 2 * Real.exp (-(ε ^ 2 * (B.card : ℝ) / 2)) ≤ dist P W := by
  have hB := one_sub_two_mul_exp_le_dist_pi pB wB hε hdist
  rw [Fintype.card_coe, show -((B.card : ℝ) * ε ^ 2) / 2 = -(ε ^ 2 * (B.card : ℝ) / 2) by ring]
    at hB
  exact hB.trans <| hP ▸ hW ▸ dist_map_le P W (fun x (i : B) ↦ x i)

/-- Mixture statistical distance lower bound from a componentwise dichotomy: if every mixture
component `P i` is either `(1 - η₁)`-far from `Q` or separated from `Q` in expectation by at
least `η₂` under an `[a, b]`-valued test function `φ`, then
`dist (w.bind P) Q ≥ η₂ / (b - a) - (|ι| + 1) * η₁`. -/
theorem dist_mixture_of_dist_or_expect {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ι → PMF α) (w : PMF ι) (Q : PMF α) (φ : α → ℝ) {a b η₁ η₂ : ℝ}
    (hab : a < b) (hφ : ∀ x, φ x ∈ Set.Icc a b) (hη₁ : 0 ≤ η₁) (hη₂ : η₂ ≤ b - a)
    (hcase : ∀ i : ι,
      (1 - η₁ ≤ dist (P i) Q) ∨
      (η₂ ≤ (∑ x, (Q x).toReal * φ x) - (∑ x, (P i x).toReal * φ x))) :
    η₂ / (b - a) - ((Fintype.card ι : ℝ) + 1) * η₁ ≤ dist (w.bind P) Q := by
  classical
  have hba : 0 < b - a := sub_pos.mpr hab
  let I₁ : Finset ι := Finset.univ.filter fun i ↦ 1 - η₁ ≤ dist (P i) Q
  let E_i : ι → Set α := fun i ↦ {x | (P i x).toReal < (Q x).toReal}
  have hEi_gap (i : ι) :
      (Q.toOuterMeasure (E_i i)).toReal - ((P i).toOuterMeasure (E_i i)).toReal = dist (P i) Q := by
    rw [dist_comm, dist_eq_toOuterMeasure_toReal_sub]
  have hEi_Q (i : ι) (hi : i ∈ I₁) : (Q.toOuterMeasure (E_i i)ᶜ).toReal ≤ η₁ := by
    rw [toOuterMeasure_toReal_compl]
    linarith [hEi_gap i, (Finset.mem_filter.mp hi).2,
      ENNReal.toReal_nonneg (a := (P i).toOuterMeasure (E_i i))]
  have hEi_P (i : ι) (hi : i ∈ I₁) : ((P i).toOuterMeasure (E_i i)).toReal ≤ η₁ := by
    linarith [hEi_gap i, (Finset.mem_filter.mp hi).2, toOuterMeasure_toReal_le_one Q (E_i i)]
  let E : Set α := ⋂ i ∈ I₁, E_i i
  have hQ_Ec : (Q.toOuterMeasure Eᶜ).toReal ≤ (Fintype.card ι : ℝ) * η₁ :=
    (toOuterMeasure_toReal_le_card_mul Q I₁ (fun i ↦ (E_i i)ᶜ)
      (fun x hx ↦ by simpa [E] using hx) hEi_Q).trans <|
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr I₁.card_le_univ) hη₁
  have hP_E (i : ι) (hi : i ∈ I₁) : ((P i).toOuterMeasure E).toReal ≤ η₁ :=
    (toOuterMeasure_toReal_mono (P i) (Set.biInter_subset_of_mem hi)).trans (hEi_P i hi)
  have hshift (R : PMF α) : ∑ x, (R x).toReal * (φ x - a) = (∑ x, (R x).toReal * φ x) - a := by
    simp only [mul_sub, Finset.sum_sub_distrib, sum_toReal_mul_const]
  by_cases hI₂ : ∃ i : ι, i ∉ I₁
  · obtain ⟨i₀, hi₀⟩ := hI₂
    have hgap_of_notMem {i : ι} (hi : i ∉ I₁) :
        η₂ ≤ (∑ x, (Q x).toReal * φ x) - (∑ x, (P i x).toReal * φ x) :=
      (hcase i).resolve_left fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    have hQ_shift : η₂ ≤ ∑ x, (Q x).toReal * (φ x - a) := by
      linarith [hgap_of_notMem hi₀, hshift Q,
        le_sum_toReal_mul_of_support (P i₀) fun x _ ↦ (hφ x).1]
    let ψ : α → ℝ := fun x ↦ if x ∈ E then φ x - a else 0
    have hψ (x : α) : ψ x ∈ Set.Icc 0 (b - a) := by
      dsimp only [ψ]
      split_ifs <;> exact ⟨by linarith [(hφ x).1], by linarith [(hφ x).2]⟩
    have hQ_ψ : (∑ x, (Q x).toReal * (φ x - a)) - (Fintype.card ι : ℝ) * η₁ * (b - a) ≤
        ∑ x, (Q x).toReal * ψ x := by
      have hbound := sum_toReal_mul_le_toOuterMeasure_mul Q
        (fun x ↦ (φ x - a) - ψ x) Eᶜ (B := b - a)
        (fun x _ hx ↦ by simp [ψ, Set.notMem_compl_iff.mp hx])
        (fun x _ hx ↦ by
          simp only [ψ, show x ∉ E from hx, ↓reduceIte, sub_zero]
          linarith [(hφ x).2])
      simp only [mul_sub, Finset.sum_sub_distrib, sum_toReal_mul_const] at hbound
      nlinarith [hshift Q]
    have hcomp (i : ι) :
        η₂ - ((Fintype.card ι : ℝ) + 1) * η₁ * (b - a) ≤
          (∑ x, (Q x).toReal * ψ x) - (∑ x, (P i x).toReal * ψ x) := by
      by_cases hi : i ∈ I₁
      · have hPi_ψ := sum_toReal_mul_le_toOuterMeasure_mul (P i) ψ E
          (fun _ _ hx ↦ by simp [ψ, hx]) (fun x _ _ ↦ (hψ x).2)
        have := hP_E i hi
        nlinarith
      · have hPi_le : ∑ x, (P i x).toReal * ψ x ≤ ∑ x, (P i x).toReal * (φ x - a) :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (by
            dsimp only [ψ]
            split_ifs <;> linarith [(hφ x).1]) ENNReal.toReal_nonneg
        have := hgap_of_notMem hi
        nlinarith [hshift Q, hshift (P i)]
    have hmix_gap :
        η₂ - ((Fintype.card ι : ℝ) + 1) * η₁ * (b - a) ≤
          (∑ x, (Q x).toReal * ψ x) - (∑ x, ((w.bind P) x).toReal * ψ x) := by
      rw [sum_bind_mul w P ψ, show (∑ x, (Q x).toReal * ψ x) -
          ∑ i, (w i).toReal * ∑ x, (P i x).toReal * ψ x =
          ∑ i, (w i).toReal * ((∑ x, (Q x).toReal * ψ x) - ∑ x, (P i x).toReal * ψ x) by
        simp only [mul_sub, Finset.sum_sub_distrib, sum_toReal_mul_const]]
      exact le_sum_toReal_mul_of_support w fun i _ ↦ hcomp i
    have hdist_mul := (le_abs_self _).trans
      (dist_comm (w.bind P) Q ▸ abs_sum_mul_sub_le_of_nonneg Q (w.bind P) ψ
        (fun x ↦ (hψ x).1) (fun x ↦ (hψ x).2))
    rw [sub_le_iff_le_add, div_le_iff₀ hba]
    linarith
  · push Not at hI₂
    have hP_mix_E : ((w.bind P).toOuterMeasure E).toReal ≤ η₁ := by
      rw [toOuterMeasure_bind_toReal]
      exact sum_toReal_mul_le_of_support w fun i _ ↦ hP_E i (hI₂ i)
    have hdist_E : (Q.toOuterMeasure E).toReal - ((w.bind P).toOuterMeasure E).toReal ≤
        dist (w.bind P) Q :=
      (le_abs_self _).trans
        (dist_comm (w.bind P) Q ▸ abs_toOuterMeasure_toReal_sub_le_dist Q (w.bind P) E)
    linarith [toOuterMeasure_toReal_add_compl Q E, (div_le_one hba).mpr hη₂]

/-- Conditioning two distributions on an event `E` divides their statistical distance by at most
`Q(E)`: `dist (P.filter E hP) (Q.filter E hQ) ≤ dist P Q / (Q.toOuterMeasure E).toReal`. -/
theorem dist_filter_le {α : Type*} [Fintype α] (P Q : PMF α) (E : Set α)
    (hP : ∃ a ∈ E, a ∈ P.support) (hQ : ∃ a ∈ E, a ∈ Q.support) :
    dist (P.filter E hP) (Q.filter E hQ) ≤ dist P Q / (Q.toOuterMeasure E).toReal := by
  set S : Set α := {a | ((Q.filter E hQ) a).toReal < ((P.filter E hP) a).toReal}
  have hPpos : 0 < (P.toOuterMeasure E).toReal := (toOuterMeasure_toReal_pos_iff P E).mpr hP
  have hQpos : 0 < (Q.toOuterMeasure E).toReal := (toOuterMeasure_toReal_pos_iff Q E).mpr hQ
  have hfilt (R : PMF α) (hR : ∃ a ∈ E, a ∈ R.support) :
      ((R.filter E hR).toOuterMeasure S).toReal * (R.toOuterMeasure E).toReal =
        (R.toOuterMeasure (E ∩ S)).toReal := by
    simpa only [ENNReal.toReal_mul] using
      congrArg ENNReal.toReal (toOuterMeasure_filter_mul_eq_inter R E S hR)
  have hsplit (R : PMF α) :
      (R.toOuterMeasure (E ∩ S)).toReal + (R.toOuterMeasure (E \ S)).toReal =
        (R.toOuterMeasure E).toReal := by
    have h := toOuterMeasure_union_of_disjoint R (s := E ∩ S) (t := E \ S)
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2)
    rw [Set.inter_union_sdiff] at h
    simpa only [ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)] using
      (congrArg ENNReal.toReal h).symm
  have h1 : (P.toOuterMeasure (E ∩ S)).toReal - (Q.toOuterMeasure (E ∩ S)).toReal ≤ dist P Q :=
    (le_abs_self _).trans (abs_toOuterMeasure_toReal_sub_le_dist P Q (E ∩ S))
  have h2 : (Q.toOuterMeasure (E \ S)).toReal - (P.toOuterMeasure (E \ S)).toReal ≤ dist P Q :=
    (le_abs_self _).trans (dist_comm P Q ▸ abs_toOuterMeasure_toReal_sub_le_dist Q P (E \ S))
  rw [dist_eq_toOuterMeasure_toReal_sub, le_div_iff₀ hQpos]
  refine le_of_mul_le_mul_left ?_ hPpos
  nlinarith [hfilt P hP, hfilt Q hQ, hsplit P, hsplit Q,
    ENNReal.toReal_nonneg (a := P.toOuterMeasure (E ∩ S)),
    ENNReal.toReal_nonneg (a := P.toOuterMeasure (E \ S))]

end Cslib.Probability.PMF
