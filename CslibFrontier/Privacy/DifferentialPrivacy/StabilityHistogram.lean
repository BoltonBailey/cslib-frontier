/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteLaplace
public import CslibFrontier.Privacy.DifferentialPrivacy.Histogram
public import CslibFrontier.Probability.IID.Fintype

import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Stability-based histograms (`noise_threshold`)

This module formalizes stability-based (thresholded) discrete-Laplace histograms
[Vadhan2016, §3.3, Theorem 3.5], corresponding to OpenDP's `noise_threshold` sparse-histogram
primitive. Unlike a full noisy histogram whose uniform `ℓ∞` error scales as `O(log |X| / (ε n))`,
a stability-based histogram releases exact zeros for empty bins, adds discrete-Laplace noise to
populated bins, and truncates noisy counts below a threshold `τ` back to zero.

Because only populated bins are perturbed (at most `n = |ι|` bins on an `n`-row dataset), the
uniform `ℓ∞` accuracy over all point queries in `X` depends only on `n`, `ε`, `δ`, and `β`, with
no dependence on the universe size `|X|`. For `0 < ε ≤ log (2 / δ)` and `0 < δ ≤ 1 / n`,
`stabilityPointQueries` is `(ε, δ)`-differentially private under `HammingAdjacent` and answers all
point queries simultaneously within error `7 * log (2 / δ) / (ε n)` except with probability at most
`δ` (`stabilityPointQueries_accuracy_vadhan`).

## Main definitions

* `Cslib.Privacy.thresholdedDiscreteLaplace`: single-bin thresholded discrete-Laplace distribution
  (exact `0` on count `0`; discrete-Laplace noise truncated to `0` below `τ` on positive counts).
* `Cslib.Privacy.stabilityHistogram`: independent coordinatewise thresholded discrete-Laplace
  histogram `Histogram X → PMF (X → ℤ)`.
* `Cslib.Privacy.stabilityPointQueries`: normalized stability-based point-query mechanism
  `(ι → X) → PMF (X → ℝ)` at scale `2 / ε` and threshold `1 + (2 / ε) * log (2 / δ)`.

## Main results

* `Cslib.Privacy.hockeyStick_thresholdedDiscreteLaplace_le`: single-bin
  `(1 / t, exp (-(τ - 1) / t))` hockey-stick indistinguishability for adjacent counts.
* `Cslib.Privacy.differentiallyPrivate_stabilityHistogram`: `(ε, δ)`-DP under `HistogramAdjacent`
  at scale `1 / ε` and threshold `1 + log (1 / δ) / ε`.
* `Cslib.Privacy.differentiallyPrivate_stabilityHistogram_rowCount` and
  `Cslib.Privacy.differentiallyPrivate_stabilityPointQueries`: `(ε, δ)`-DP under `HammingAdjacent`
  via independent two-coordinate composition [Vadhan2016, §3.3, Theorem 3.5].
* `Cslib.Privacy.stabilityHistogram_accuracy`: universe-independent `ℓ∞` accuracy bound depending
  only on the number of populated bins.
* `Cslib.Privacy.stabilityPointQueries_accuracy` and
  `Cslib.Privacy.stabilityPointQueries_accuracy_vadhan`: universe-independent
  `O(log (1 / δ) / (ε n))` point-query accuracy [Vadhan2016, §3.3, Theorem 3.5].

## References

* [Vadhan2016]
-/

open scoped ENNReal

public section

namespace Cslib.Privacy

section SingleBin

open Classical in
/-- Single-bin thresholded discrete-Laplace distribution: returns `0` deterministically when
`c = 0`, and otherwise adds `discreteLaplace t ht` noise to `c` and truncates values strictly
below `τ` to `0` [Vadhan2016, §3.3, Theorem 3.5]. -/
noncomputable def thresholdedDiscreteLaplace (t : ℝ) (ht : 0 < t) (τ : ℝ) (c : ℕ) : PMF ℤ :=
  if c = 0 then PMF.pure 0
  else (discreteLaplace t ht).map fun z : ℤ =>
    if (((c : ℤ) + z : ℤ) : ℝ) < τ then (0 : ℤ) else (c : ℤ) + z

/-- Specification equation for `thresholdedDiscreteLaplace` on an empty bin. -/
@[simp] theorem thresholdedDiscreteLaplace_zero (t : ℝ) (ht : 0 < t) (τ : ℝ) :
    thresholdedDiscreteLaplace t ht τ 0 = PMF.pure 0 := by
  simp [thresholdedDiscreteLaplace]

open Classical in
/-- Specification equation for `thresholdedDiscreteLaplace` on a populated bin. -/
theorem thresholdedDiscreteLaplace_of_ne_zero (t : ℝ) (ht : 0 < t) (τ : ℝ) {c : ℕ} (hc : c ≠ 0) :
    thresholdedDiscreteLaplace t ht τ c =
      (discreteLaplace t ht).map fun z : ℤ =>
        if (((c : ℤ) + z : ℤ) : ℝ) < τ then (0 : ℤ) else (c : ℤ) + z := by
  simp [thresholdedDiscreteLaplace, hc]

private theorem discreteLaplace_toOuterMeasure_ge_le (t : ℝ) (ht : 0 < t) {a : ℝ} (ha : 0 ≤ a) :
    (discreteLaplace t ht).toOuterMeasure {z : ℤ | a ≤ (z : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-a / t)) := by
  have hset : {z : ℤ | a ≤ (z : ℝ)} = Set.Ici (⌈a⌉₊ : ℤ) := Set.ext fun z => by
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · intro hz
      have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast ha.trans hz
      have hz' : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz0
      have hnat : ⌈a⌉₊ ≤ z.toNat := Nat.ceil_le.mpr (hz'.symm ▸ hz)
      omega
    · intro hz
      exact (Nat.le_ceil a).trans (by exact_mod_cast hz)
  have hscale : (1 : ℝ) / (1 / t) = t := one_div_one_div t
  have htail := discreteLaplace_toOuterMeasure_Ici (ε := 1 / t) (by positivity) ⌈a⌉₊
  simp only [hscale] at htail
  rw [hset, htail]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp_pos : 0 < Real.exp (1 / t) := Real.exp_pos _
  have hnum : Real.exp (-(1 / t) * ((⌈a⌉₊ : ℝ) - 1)) =
      Real.exp (-(⌈a⌉₊ : ℝ) / t) * Real.exp (1 / t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hnum, div_le_iff₀ (by positivity)]
  have hle : Real.exp (-(⌈a⌉₊ : ℝ) / t) ≤ Real.exp (-a / t) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (Nat.le_ceil a)) ht.le)
  nlinarith [Real.exp_pos (-a / t)]

private theorem thresholdedDiscreteLaplace_one_ne_zero_le {t τ : ℝ} (ht : 0 < t) (hτ : 1 ≤ τ) :
    (thresholdedDiscreteLaplace t ht τ 1).toOuterMeasure ({0}ᶜ : Set ℤ) ≤
      ENNReal.ofReal (Real.exp (-(τ - 1) / t)) := by
  classical
  rw [thresholdedDiscreteLaplace_of_ne_zero t ht τ one_ne_zero, PMF.toOuterMeasure_map_apply]
  refine ((discreteLaplace t ht).toOuterMeasure.mono fun z hz => ?_).trans
    (discreteLaplace_toOuterMeasure_ge_le t ht (sub_nonneg.mpr hτ))
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff] at hz
  simp only [Set.mem_ofPred_eq]
  by_contra hlt
  push Not at hlt
  have hlt' : ((((1 : ℕ) : ℤ) + z : ℤ) : ℝ) < τ := by cast_linarith
  split_ifs at hz with h
  · exact hz rfl
  · exact h hlt'

/-- Single-bin hockey-stick indistinguishability for `thresholdedDiscreteLaplace`: adjacent counts
(`Nat.dist c₁ c₂ ≤ 1`) are `(1 / t, exp (-(τ - 1) / t))`-indistinguishable for every `τ : ℝ`. -/
theorem hockeyStick_thresholdedDiscreteLaplace_le {t : ℝ} (ht : 0 < t) (τ : ℝ)
    {c₁ c₂ : ℕ} (hc : Nat.dist c₁ c₂ ≤ 1) :
    Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp (1 / t)))
        (thresholdedDiscreteLaplace t ht τ c₁) (thresholdedDiscreteLaplace t ht τ c₂) ≤
      ENNReal.ofReal (Real.exp (-(τ - 1) / t)) := by
  classical
  by_cases hτ : 1 ≤ τ
  swap
  · push Not at hτ
    have hge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (-(τ - 1) / t)) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (div_nonneg (by linarith) ht.le))
    exact (Probability.PMF.hockeyStick_le_one _ _ _).trans hge
  have hone_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (1 / t)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
  by_cases h1 : c₁ = 0 <;> by_cases h2 : c₂ = 0
  · subst h1; subst h2
    rw [Probability.PMF.hockeyStick_self hone_le]
    exact zero_le
  · subst h1
    have hc2 : c₂ = 1 := by simp only [Nat.dist_zero_left] at hc; omega
    subst hc2
    rw [← Probability.PMF.forall_toOuterMeasure_le_iff_hockeyStick_le ENNReal.ofReal_ne_top]
    intro S
    rw [thresholdedDiscreteLaplace_zero, PMF.toOuterMeasure_pure_apply]
    by_cases h0 : (0 : ℤ) ∈ S
    · simp only [h0, ↓reduceIte]
      calc (1 : ℝ≥0∞)
          = (thresholdedDiscreteLaplace t ht τ 1).toOuterMeasure {0} +
              (thresholdedDiscreteLaplace t ht τ 1).toOuterMeasure ({0}ᶜ) :=
            (Probability.PMF.toOuterMeasure_add_compl_ennreal _ {0}).symm
        _ ≤ (thresholdedDiscreteLaplace t ht τ 1).toOuterMeasure S +
              ENNReal.ofReal (Real.exp (-(τ - 1) / t)) := by
            gcongr
            · exact Set.singleton_subset_iff.mpr h0
            · exact thresholdedDiscreteLaplace_one_ne_zero_le ht hτ
        _ ≤ ENNReal.ofReal (Real.exp (1 / t)) *
              (thresholdedDiscreteLaplace t ht τ 1).toOuterMeasure S +
              ENNReal.ofReal (Real.exp (-(τ - 1) / t)) := by
            gcongr
            exact le_mul_of_one_le_left zero_le hone_le
    · simp only [h0, ↓reduceIte]
      exact zero_le
  · subst h2
    have hc1 : c₁ = 1 := by simp only [Nat.dist_zero_right] at hc; omega
    subst hc1
    rw [← Probability.PMF.forall_toOuterMeasure_le_iff_hockeyStick_le ENNReal.ofReal_ne_top]
    intro S
    rw [thresholdedDiscreteLaplace_zero, PMF.toOuterMeasure_pure_apply]
    by_cases h0 : (0 : ℤ) ∈ S
    · simp only [h0, ↓reduceIte, mul_one]
      exact (Probability.PMF.toOuterMeasure_le_one _ _).trans (hone_le.trans le_self_add)
    · simp only [h0, ↓reduceIte, mul_zero, zero_add]
      have hsub : S ⊆ ({0}ᶜ : Set ℤ) := fun z hz hzeq => h0 (hzeq ▸ hz)
      exact ((thresholdedDiscreteLaplace t ht τ 1).toOuterMeasure.mono hsub).trans
        (thresholdedDiscreteLaplace_one_ne_zero_le ht hτ)
  · have hmap (c : ℕ) (hc0 : c ≠ 0) :
        thresholdedDiscreteLaplace t ht τ c =
          ((discreteLaplace t ht).map fun z : ℤ => (c : ℤ) + z).map
            fun y : ℤ => if (y : ℝ) < τ then (0 : ℤ) else y := by
      rw [thresholdedDiscreteLaplace_of_ne_zero t ht τ hc0, PMF.map_comp]
      rfl
    rw [hmap c₁ h1, hmap c₂ h2]
    refine (Probability.PMF.hockeyStick_map_le _ _ _ _).trans ?_
    have hzero :
        Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp (1 / t)))
          ((discreteLaplace t ht).map fun z : ℤ => (c₁ : ℤ) + z)
          ((discreteLaplace t ht).map fun z : ℤ => (c₂ : ℤ) + z) = 0 := by
      rw [Probability.PMF.hockeyStick_eq_zero_iff]
      intro y
      rw [Probability.PMF.map_apply_eq_of_unique _ (a₀ := y - (c₁ : ℤ)) (by omega)
          fun _ _ h => by omega,
        Probability.PMF.map_apply_eq_of_unique _ (a₀ := y - (c₂ : ℤ)) (by omega)
          fun _ _ h => by omega]
      have hd : |(((c₁ : ℤ) - (c₂ : ℤ) : ℤ) : ℝ)| ≤ 1 := by
        have h12 : |(c₁ : ℤ) - (c₂ : ℤ)| ≤ 1 := by
          rw [abs_le]
          unfold Nat.dist at hc
          omega
        exact_mod_cast h12
      simpa only [show y - (c₁ : ℤ) + ((c₁ : ℤ) - (c₂ : ℤ)) = y - (c₂ : ℤ) by ring] using
        discreteLaplace_apply_le t ht (y - (c₁ : ℤ)) ((c₁ : ℤ) - (c₂ : ℤ)) hd
    rw [hzero]
    exact zero_le

end SingleBin

section ProductHelpers

private theorem hockeyStick_piFin_le {α : Type*} :
    ∀ {n : ℕ} (μ ν : Fin n → PMF α) (ε : Fin n → ℝ) (δ : Fin n → ℝ≥0∞),
      (∀ i, Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp (ε i))) (μ i) (ν i) ≤ δ i) →
      Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp (∑ i, ε i)))
        (Probability.PMF.piFin μ) (Probability.PMF.piFin ν) ≤ ∑ i, δ i
  | 0, μ, ν, _, _, _ => by
    have heq : Probability.PMF.piFin μ = Probability.PMF.piFin ν := by
      ext w
      simp [Probability.PMF.piFin_apply]
    simp [heq, Probability.PMF.hockeyStick_self le_rfl]
  | n + 1, μ, ν, ε, δ, h => by
    have hsplit (ρ : Fin (n + 1) → PMF α) :
        Probability.PMF.piFin ρ =
          ((ρ 0).bind fun a =>
            (Probability.PMF.piFin (fun i : Fin n => ρ i.succ)).bind fun v =>
              PMF.pure (a, v)).map fun p => Fin.cons p.1 p.2 := by
      simp only [Probability.PMF.piFin, PMF.map_bind, PMF.pure_map]
      rfl
    rw [hsplit μ, hsplit ν, Fin.sum_univ_succ, Fin.sum_univ_succ, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine (Probability.PMF.hockeyStick_map_le _ _ _ _).trans ?_
    have ih := hockeyStick_piFin_le (fun i : Fin n => μ i.succ) (fun i : Fin n => ν i.succ)
      (fun i => ε i.succ) (fun i => δ i.succ) (fun i => h i.succ)
    exact (Probability.PMF.hockeyStick_bind_pair_le ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      (μ 0) (ν 0) fun _ _ => ih).trans (add_le_add (h 0) le_rfl)

private theorem hockeyStick_piFintype_le {E α : Type*} [Fintype E]
    (μ ν : E → PMF α) (ε : E → ℝ) (δ : E → ℝ≥0∞)
    (h : ∀ x, Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp (ε x))) (μ x) (ν x) ≤ δ x) :
    Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp (∑ x, ε x)))
      (Probability.PMF.piFintype μ) (Probability.PMF.piFintype ν) ≤ ∑ x, δ x := by
  let σ : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  rw [Probability.PMF.piFintype_eq_map_piFin μ σ, Probability.PMF.piFintype_eq_map_piFin ν σ,
    ← Fintype.sum_equiv σ (fun i => ε (σ i)) ε fun _ => rfl,
    ← Fintype.sum_equiv σ (fun i => δ (σ i)) δ fun _ => rfl]
  exact (Probability.PMF.hockeyStick_map_le _ _ _ _).trans
    (hockeyStick_piFin_le (fun i => μ (σ i)) (fun i => ν (σ i)) (fun i => ε (σ i))
      (fun i => δ (σ i)) fun i => h (σ i))

private theorem piFintype_map_eval {E α : Type*} [Fintype E] (μ : E → PMF α) (y : E) :
    (Probability.PMF.piFintype μ).map (fun w => w y) = μ y := by
  let σ : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  rw [Probability.PMF.piFintype_eq_map_piFin μ σ, PMF.map_comp]
  simpa [Function.comp_def] using Probability.PMF.piFin_map_eval (fun i => μ (σ i)) (σ.symm y)

end ProductHelpers

section Mechanism

/-- Stability-based (thresholded) discrete-Laplace histogram mechanism: applies
`thresholdedDiscreteLaplace t ht τ` independently to every bin `y : X`
[Vadhan2016, §3.3, Theorem 3.5]. -/
noncomputable def stabilityHistogram {X : Type*} [Fintype X]
    (t : ℝ) (ht : 0 < t) (τ : ℝ) (h : Histogram X) : PMF (X → ℤ) :=
  Probability.PMF.piFintype fun y => thresholdedDiscreteLaplace t ht τ (h y)

/-- Defining product equation for `stabilityHistogram`. -/
theorem stabilityHistogram_eq_piFintype {X : Type*} [Fintype X]
    (t : ℝ) (ht : 0 < t) (τ : ℝ) (h : Histogram X) :
    stabilityHistogram t ht τ h =
      Probability.PMF.piFintype fun y => thresholdedDiscreteLaplace t ht τ (h y) := by
  rfl

/-- Pointwise mass formula for `stabilityHistogram`. -/
theorem stabilityHistogram_apply {X : Type*} [Fintype X]
    (t : ℝ) (ht : 0 < t) (τ : ℝ) (h : Histogram X) (a : X → ℤ) :
    stabilityHistogram t ht τ h a = ∏ y, thresholdedDiscreteLaplace t ht τ (h y) (a y) := by
  rw [stabilityHistogram_eq_piFintype, Probability.PMF.piFintype_apply]

/-- **Add/remove privacy of `stabilityHistogram`:** at noise scale `1 / ε` and threshold
`1 + log (1 / δ) / ε`, `stabilityHistogram` is `(ε, δ)`-differentially private under
`HistogramAdjacent` for every `ε > 0` and `δ > 0`. -/
theorem differentiallyPrivate_stabilityHistogram {X : Type*} [Fintype X]
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) :
    DifferentiallyPrivate (HistogramAdjacent (X := X))
      (stabilityHistogram (1 / ε) (by positivity) (1 + Real.log (1 / δ) / ε))
      ε (ENNReal.ofReal δ) := by
  classical
  rw [DifferentiallyPrivate.iff_hockeyStick_le]
  intro h₁ h₂ hadj
  by_cases heq : h₁ = h₂
  · subst heq
    have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε.le)
    rw [Probability.PMF.hockeyStick_self hone]
    exact zero_le
  · obtain ⟨y₀, hy₀⟩ := Function.ne_iff.mp heq
    have hd_pos : 1 ≤ Nat.dist (h₁ y₀) (h₂ y₀) :=
      Nat.one_le_iff_ne_zero.mpr (fun h0 => hy₀ (Nat.eq_of_dist_eq_zero h0))
    have hsum_le : ∑ y : X, Nat.dist (h₁ y) (h₂ y) ≤ 1 := hadj
    have hsplit : Nat.dist (h₁ y₀) (h₂ y₀) +
        ∑ y ∈ Finset.univ.erase y₀, Nat.dist (h₁ y) (h₂ y) ≤ 1 := by
      rwa [Finset.add_sum_erase Finset.univ (fun y => Nat.dist (h₁ y) (h₂ y))
        (Finset.mem_univ y₀)]
    have hother : ∀ y ≠ y₀, h₁ y = h₂ y := fun y hy => by
      have h0 : Nat.dist (h₁ y) (h₂ y) = 0 := by
        have hle := Finset.single_le_sum (f := fun z => Nat.dist (h₁ z) (h₂ z))
          (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩)
        omega
      exact Nat.eq_of_dist_eq_zero h0
    have hhs := hockeyStick_piFintype_le
      (fun y => thresholdedDiscreteLaplace (1 / ε) (by positivity)
        (1 + Real.log (1 / δ) / ε) (h₁ y))
      (fun y => thresholdedDiscreteLaplace (1 / ε) (by positivity)
        (1 + Real.log (1 / δ) / ε) (h₂ y))
      (fun y => if y = y₀ then ε else 0)
      (fun y => if y = y₀ then ENNReal.ofReal δ else 0)
      (fun y => by
        by_cases hy : y = y₀
        · subst hy
          simp only [↓reduceIte]
          have hstep := hockeyStick_thresholdedDiscreteLaplace_le
            (t := 1 / ε) (by positivity) (1 + Real.log (1 / δ) / ε) (c₁ := h₁ y) (c₂ := h₂ y)
            (by omega)
          have he1 : 1 / (1 / ε) = ε := one_div_one_div ε
          have hd1 : -((1 + Real.log (1 / δ) / ε) - 1) / (1 / ε) = Real.log δ := by
            rw [add_sub_cancel_left, one_div, Real.log_inv]
            field_simp
          rwa [he1, hd1, Real.exp_log hδ0] at hstep
        · simp only [hy, ↓reduceIte, hother y hy, Real.exp_zero, ENNReal.ofReal_one,
            Probability.PMF.hockeyStick_self le_rfl, le_refl])
    simpa only [stabilityHistogram_eq_piFintype, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      using hhs

/-- **Row-replacement privacy of `stabilityHistogram` on `rowCount`** [Vadhan2016, §3.3,
Theorem 3.5]: at noise scale `2 / ε` and threshold `1 + (2 / ε) * log (2 / δ)`, releasing
`stabilityHistogram` of `rowCount x` is `(ε, δ)`-differentially private under `HammingAdjacent`
for every `ε > 0` and `δ > 0`. -/
theorem differentiallyPrivate_stabilityHistogram_rowCount {ι X : Type*}
    [Fintype ι] [Fintype X] [DecidableEq X]
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) :
    DifferentiallyPrivate HammingAdjacent
      (fun x : ι → X =>
        stabilityHistogram (2 / ε) (by positivity) (1 + (2 / ε) * Real.log (2 / δ)) (rowCount x))
      ε (ENNReal.ofReal δ) := by
  classical
  rw [DifferentiallyPrivate.iff_hockeyStick_le]
  intro x y hadj
  by_cases hxy : x = y
  · subst hxy
    have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε.le)
    rw [Probability.PMF.hockeyStick_self hone]
    exact zero_le
  · obtain ⟨i, hxi⟩ := Function.ne_iff.mp hxy
    have hrc (b : X) :
        rowCount x b = ((Finset.univ.erase i).filter (fun j => x j = b)).card +
          (if x i = b then 1 else 0) ∧
        rowCount y b = ((Finset.univ.erase i).filter (fun j => x j = b)).card +
          (if y i = b then 1 else 0) := by
      have hcount (z : ι → X) :
          rowCount z b = ((Finset.univ.erase i).filter (fun j => z j = b)).card +
            (if z i = b then 1 else 0) := by
        rw [rowCount_apply]
        nth_rw 1 [← Finset.insert_erase (Finset.mem_univ i)]
        rw [Finset.filter_insert]
        by_cases hzb : z i = b
        · simp only [hzb, ↓reduceIte, Finset.card_insert_of_notMem
            (fun h => Finset.notMem_erase i Finset.univ (Finset.mem_filter.mp h).1)]
        · simp [hzb]
      have herase : ((Finset.univ.erase i).filter (fun j => y j = b)).card =
          ((Finset.univ.erase i).filter (fun j => x j = b)).card := by
        congr 1
        exact Finset.filter_congr fun j hj => by
          rw [hadj.eq_of_ne hxi (Finset.mem_erase.mp hj).1]
      exact ⟨hcount x, herase ▸ hcount y⟩
    have hhs := hockeyStick_piFintype_le
      (fun b => thresholdedDiscreteLaplace (2 / ε) (by positivity)
        (1 + (2 / ε) * Real.log (2 / δ)) (rowCount x b))
      (fun b => thresholdedDiscreteLaplace (2 / ε) (by positivity)
        (1 + (2 / ε) * Real.log (2 / δ)) (rowCount y b))
      (fun b => if b = x i ∨ b = y i then ε / 2 else 0)
      (fun b => if b = x i ∨ b = y i then ENNReal.ofReal (δ / 2) else 0)
      (fun b => by
        obtain ⟨hcx, hcy⟩ := hrc b
        by_cases hb : b = x i ∨ b = y i
        · simp only [hb, ↓reduceIte]
          have hdist : Nat.dist (rowCount x b) (rowCount y b) ≤ 1 := by
            rw [hcx, hcy]
            split_ifs <;> simp [Nat.dist]
          have hstep := hockeyStick_thresholdedDiscreteLaplace_le
            (t := 2 / ε) (by positivity) (1 + (2 / ε) * Real.log (2 / δ)) hdist
          have he1 : 1 / (2 / ε) = ε / 2 := by field_simp
          have hd1 : -((1 + (2 / ε) * Real.log (2 / δ)) - 1) / (2 / ε) = Real.log (δ / 2) := by
            rw [add_sub_cancel_left, neg_div, mul_div_cancel_left₀ _ (by positivity),
              ← Real.log_inv, inv_div]
          rwa [he1, hd1, Real.exp_log (by positivity)] at hstep
        · push Not at hb
          have hbx : ¬ x i = b := Ne.symm hb.1
          have hby : ¬ y i = b := Ne.symm hb.2
          have hsame : rowCount x b = rowCount y b := by simp [hcx, hcy, hbx, hby]
          simp only [hb.1, hb.2, or_self, ↓reduceIte, hsame, Real.exp_zero, ENNReal.ofReal_one,
            Probability.PMF.hockeyStick_self le_rfl, le_refl])
    have hset : Finset.univ.filter (fun b : X => b = x i ∨ b = y i) = {x i, y i} := by
      ext b; simp
    have hsum_eps : (∑ b : X, if b = x i ∨ b = y i then ε / 2 else 0) = ε := by
      rw [← Finset.sum_filter, hset, Finset.sum_pair hxi]
      ring
    have hsum_delta :
        (∑ b : X, if b = x i ∨ b = y i then ENNReal.ofReal (δ / 2) else 0) =
          ENNReal.ofReal δ := by
      rw [← Finset.sum_filter, hset, Finset.sum_pair hxi, ← ENNReal.ofReal_add (by positivity)
        (by positivity)]
      congr 1
      ring
    simpa only [stabilityHistogram_eq_piFintype, hsum_eps, hsum_delta] using hhs

/-- Normalized stability-based point-query mechanism [Vadhan2016, §3.3, Theorem 3.5]: releases
`a y / |ι|` for every `y : X`, where `a ~ stabilityHistogram (2 / ε) _ (1 + (2 / ε) * log (2 / δ))
(rowCount x)`. -/
noncomputable def stabilityPointQueries {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X]
    (ε δ : ℝ) (hε : 0 < ε) (x : ι → X) : PMF (X → ℝ) :=
  (stabilityHistogram (2 / ε) (by positivity) (1 + (2 / ε) * Real.log (2 / δ)) (rowCount x)).map
    fun a y => (a y : ℝ) / (Fintype.card ι : ℝ)

/-- Defining pushforward equation for `stabilityPointQueries`. -/
theorem stabilityPointQueries_eq_map {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X]
    (ε δ : ℝ) (hε : 0 < ε) (x : ι → X) :
    stabilityPointQueries ε δ hε x =
      (stabilityHistogram (2 / ε) (by positivity) (1 + (2 / ε) * Real.log (2 / δ)) (rowCount x)).map
        fun a y => (a y : ℝ) / (Fintype.card ι : ℝ) := by
  rfl

/-- **Privacy of `stabilityPointQueries`** [Vadhan2016, §3.3, Theorem 3.5]: for every `ε > 0` and
`δ > 0`, `stabilityPointQueries ε δ hε` is `(ε, δ)`-differentially private under
`HammingAdjacent`. -/
theorem differentiallyPrivate_stabilityPointQueries {ι X : Type*}
    [Fintype ι] [Fintype X] [DecidableEq X]
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) :
    DifferentiallyPrivate HammingAdjacent (stabilityPointQueries (ι := ι) (X := X) ε δ hε)
      ε (ENNReal.ofReal δ) :=
  (differentiallyPrivate_stabilityHistogram_rowCount (ι := ι) (X := X) hε hδ0).map _

end Mechanism

section Accuracy

open Classical in
private theorem abs_threshold_sub_le {c : ℕ} {z : ℤ} {τ : ℝ} (hτ : 0 ≤ τ) :
    |((if (((c : ℤ) + z : ℤ) : ℝ) < τ then (0 : ℤ) else (c : ℤ) + z : ℤ) : ℝ) - (c : ℝ)| ≤
      τ + |(z : ℝ)| := by
  split_ifs with hlt
  · simp only [Int.cast_zero, zero_sub, abs_neg, Nat.abs_cast]
    have hlt' : (c : ℝ) + (z : ℝ) < τ := by cast_linarith
    linarith [neg_le_abs (z : ℝ)]
  · push_cast
    rw [add_sub_cancel_left]
    linarith

private theorem thresholdedDiscreteLaplace_err_le {t τ u : ℝ} (ht : 0 < t) (hτ : 0 ≤ τ)
    (hu : 0 ≤ u) {c : ℕ} (hc : c ≠ 0) :
    (thresholdedDiscreteLaplace t ht τ c).toOuterMeasure {a : ℤ | τ + u < |(a : ℝ) - (c : ℝ)|} ≤
      ENNReal.ofReal (2 * Real.exp (-u / t)) := by
  classical
  rw [thresholdedDiscreteLaplace_of_ne_zero t ht τ hc, PMF.toOuterMeasure_map_apply]
  refine ((discreteLaplace t ht).toOuterMeasure.mono fun z hz => ?_).trans
    (discreteLaplace_toOuterMeasure_lt_abs_le t ht hu)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hz ⊢
  linarith [abs_threshold_sub_le (c := c) (z := z) hτ]

/-- **Universe-independent `ℓ∞` accuracy of `stabilityHistogram`:** if `h : Histogram X` has at
most `n > 0` populated bins (`0 < h y`), then for every `t > 0`, `τ ≥ 0`, and `β > 0`,
`stabilityHistogram t ht τ h` estimates every bin `y : X` within `τ + t * log (2 n / β)` except
with probability at most `β` — independent of `|X|`. -/
theorem stabilityHistogram_accuracy {X : Type*} [Fintype X]
    {t τ : ℝ} (ht : 0 < t) (hτ : 0 ≤ τ) (h : Histogram X)
    {n : ℕ} (hn0 : 0 < n) (hn : (Finset.univ.filter fun y => 0 < h y).card ≤ n)
    {β : ℝ} (hβ : 0 < β) :
    (stabilityHistogram t ht τ h).toOuterMeasure
        {a : X → ℤ | ∃ y : X, τ + t * Real.log (2 * (n : ℝ) / β) < |(a y : ℝ) - (h y : ℝ)|} ≤
      ENNReal.ofReal β := by
  classical
  set S : Finset X := Finset.univ.filter fun y => 0 < h y
  set r : ℝ := τ + t * Real.log (2 * (n : ℝ) / β)
  by_cases hβ_big : 2 * (n : ℝ) ≤ β
  · have h1β : (1 : ℝ) ≤ β := by cast_linarith
    exact (Probability.PMF.toOuterMeasure_le_one _ _).trans
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1β)
  · push Not at hβ_big
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hu : 0 ≤ t * Real.log (2 * (n : ℝ) / β) :=
      mul_nonneg ht.le (Real.log_nonneg ((one_le_div hβ).mpr hβ_big.le))
    have hsub :
        {a : X → ℤ | ∃ y : X, r < |(a y : ℝ) - (h y : ℝ)|} ∩
          (stabilityHistogram t ht τ h).support ⊆
        ⋃ y ∈ S, {a : X → ℤ | r < |(a y : ℝ) - (h y : ℝ)|} := by
      rintro a ⟨⟨y, hy⟩, ha⟩
      refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩) hy
      by_contra h0
      have hy0 : h y = 0 := by omega
      rw [PMF.mem_support_iff, stabilityHistogram_apply] at ha
      have hay_ne : thresholdedDiscreteLaplace t ht τ (h y) (a y) ≠ 0 := fun hz =>
        ha (Finset.prod_eq_zero (Finset.mem_univ y) hz)
      rw [hy0, thresholdedDiscreteLaplace_zero, PMF.pure_apply] at hay_ne
      have hay : a y = 0 := by
        by_contra hne
        exact hay_ne (ite_eq_right fun h0 => absurd h0 hne)
      simp only [r, hay, hy0, Int.cast_zero, Nat.cast_zero, sub_self, abs_zero] at hy
      linarith
    calc (stabilityHistogram t ht τ h).toOuterMeasure
            {a : X → ℤ | ∃ y : X, r < |(a y : ℝ) - (h y : ℝ)|}
        = (stabilityHistogram t ht τ h).toOuterMeasure
            ({a : X → ℤ | ∃ y : X, r < |(a y : ℝ) - (h y : ℝ)|} ∩
              (stabilityHistogram t ht τ h).support) :=
          (PMF.toOuterMeasure_apply_inter_support _ _).symm
      _ ≤ (stabilityHistogram t ht τ h).toOuterMeasure
            (⋃ y ∈ S, {a : X → ℤ | r < |(a y : ℝ) - (h y : ℝ)|}) :=
          (stabilityHistogram t ht τ h).toOuterMeasure.mono hsub
      _ ≤ ∑ y ∈ S, (stabilityHistogram t ht τ h).toOuterMeasure
            {a : X → ℤ | r < |(a y : ℝ) - (h y : ℝ)|} :=
          MeasureTheory.measure_biUnion_finset_le
            (μ := (stabilityHistogram t ht τ h).toOuterMeasure) _ _
      _ ≤ ∑ _y ∈ S, ENNReal.ofReal (β / (n : ℝ)) := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hy_pos : h y ≠ 0 := (Finset.mem_filter.mp hy).2.ne'
          have hmarg :
              (stabilityHistogram t ht τ h).toOuterMeasure
                {a : X → ℤ | r < |(a y : ℝ) - (h y : ℝ)|} =
              (thresholdedDiscreteLaplace t ht τ (h y)).toOuterMeasure
                {z : ℤ | r < |(z : ℝ) - (h y : ℝ)|} := by
            rw [← piFintype_map_eval (fun b => thresholdedDiscreteLaplace t ht τ (h b)) y,
              PMF.toOuterMeasure_map_apply]
            rfl
          rw [hmarg]
          refine (thresholdedDiscreteLaplace_err_le ht hτ hu hy_pos).trans ?_
          refine ENNReal.ofReal_le_ofReal ?_
          have hexp : -(t * Real.log (2 * (n : ℝ) / β)) / t = Real.log (β / (2 * (n : ℝ))) := by
            rw [neg_div, mul_div_cancel_left₀ _ ht.ne', ← Real.log_inv, inv_div]
          rw [hexp, Real.exp_log (by positivity)]
          field_simp
          exact le_rfl
      _ = (S.card : ℝ≥0∞) * ENNReal.ofReal (β / (n : ℝ)) := by simp
      _ ≤ (n : ℝ≥0∞) * ENNReal.ofReal (β / (n : ℝ)) := by gcongr
      _ = ENNReal.ofReal β := by
          rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
            mul_div_cancel₀ _ hn_pos.ne']

/-- **Universe-independent point-query accuracy of `stabilityPointQueries`** [Vadhan2016, §3.3,
Theorem 3.5]: for every `ε > 0`, `δ ∈ (0, 2]`, `β > 0`, and nonempty dataset `x : ι → X`,
`stabilityPointQueries ε δ hε x` answers all point queries simultaneously within error
`(1 + (2 / ε) * log (2 / δ) + (2 / ε) * log (2 |ι| / β)) / |ι|` except with probability at most
`β`. -/
theorem stabilityPointQueries_accuracy {ι X : Type*}
    [Fintype ι] [Nonempty ι] [Fintype X] [DecidableEq X]
    {ε δ β : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) (hβ : 0 < β) (x : ι → X) :
    (stabilityPointQueries ε δ hε x).toOuterMeasure
        {a : X → ℝ | ∃ y : X,
          (1 + (2 / ε) * Real.log (2 / δ) + (2 / ε) * Real.log (2 * (Fintype.card ι : ℝ) / β)) /
            (Fintype.card ι : ℝ) < |a y - (rowCount x y : ℝ) / (Fintype.card ι : ℝ)|} ≤
      ENNReal.ofReal β := by
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hcard : (Finset.univ.filter fun y : X => 0 < rowCount x y).card ≤ Fintype.card ι := by
    calc (Finset.univ.filter fun y : X => 0 < rowCount x y).card
        ≤ (Finset.univ.image x).card := Finset.card_le_card fun y hy => by
          have hpos : 0 < (Finset.univ.filter fun i : ι => x i = y).card := by
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and, rowCount_apply] using hy
          obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = Fintype.card ι := Finset.card_univ
  have hτ : 0 ≤ 1 + (2 / ε) * Real.log (2 / δ) := by
    have hlog : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ2)
    linarith [mul_nonneg (show 0 ≤ 2 / ε by positivity) hlog]
  rw [stabilityPointQueries_eq_map, PMF.toOuterMeasure_map_apply]
  refine ((stabilityHistogram _ _ _ _).toOuterMeasure.mono fun a ha => ?_).trans
    (stabilityHistogram_accuracy (t := 2 / ε) (by positivity) hτ (rowCount x) Fintype.card_pos
      hcard hβ)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at ha ⊢
  obtain ⟨y, hy⟩ := ha
  refine ⟨y, ?_⟩
  have hsub : |(a y : ℝ) / (Fintype.card ι : ℝ) - (rowCount x y : ℝ) / (Fintype.card ι : ℝ)| =
      |(a y : ℝ) - (rowCount x y : ℝ)| / (Fintype.card ι : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hn_pos]
  rw [hsub, div_lt_div_iff_of_pos_right hn_pos] at hy
  exact hy

/-- **Vadhan Theorem 3.5 headline regime** [Vadhan2016, §3.3, Theorem 3.5]: whenever
`0 < δ ≤ 1 / |ι|` and `0 < ε ≤ log (2 / δ)` (which includes `ε ∈ (0, log |ι|)` and
`δ ∈ (0, 1 / |ι|)`), `stabilityPointQueries ε δ hε x` answers all point queries in `X`
simultaneously within error `7 * log (2 / δ) / (ε * |ι|)` except with probability at most `δ`
— independent of `|X|`. -/
theorem stabilityPointQueries_accuracy_vadhan {ι X : Type*}
    [Fintype ι] [Nonempty ι] [Fintype X] [DecidableEq X]
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδn : δ ≤ 1 / (Fintype.card ι : ℝ))
    (hε_le : ε ≤ Real.log (2 / δ)) (x : ι → X) :
    (stabilityPointQueries ε δ hε x).toOuterMeasure
        {a : X → ℝ | ∃ y : X,
          7 * Real.log (2 / δ) / (ε * (Fintype.card ι : ℝ)) <
            |a y - (rowCount x y : ℝ) / (Fintype.card ι : ℝ)|} ≤
      ENNReal.ofReal δ := by
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hn1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hδ1 : δ ≤ 1 := hδn.trans (div_le_one_of_le₀ hn1 hn_pos.le)
  have hδ2 : δ ≤ 2 := by linarith
  refine ((stabilityPointQueries ε δ hε x).toOuterMeasure.mono fun a ha => ?_).trans
    (stabilityPointQueries_accuracy hε hδ0 hδ2 hδ0 x)
  simp only [Set.mem_ofPred_eq] at ha ⊢
  obtain ⟨y, hy⟩ := ha
  refine ⟨y, lt_of_le_of_lt ?_ hy⟩
  have h2n_le : 2 * (Fintype.card ι : ℝ) / δ ≤ (2 / δ) ^ 2 := by
    have hn_le : (Fintype.card ι : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ0).mpr
      (by rwa [le_div_iff₀ hn_pos, mul_comm] at hδn)
    calc 2 * (Fintype.card ι : ℝ) / δ
        ≤ 2 * (1 / δ) / δ := by gcongr
      _ = 2 / δ ^ 2 := by ring
      _ ≤ 4 / δ ^ 2 := by gcongr; norm_num
      _ = (2 / δ) ^ 2 := by ring
  have hlog_le : Real.log (2 * (Fintype.card ι : ℝ) / δ) ≤ 2 * Real.log (2 / δ) := by
    calc Real.log (2 * (Fintype.card ι : ℝ) / δ)
        ≤ Real.log ((2 / δ) ^ 2) := Real.log_le_log (by positivity) h2n_le
      _ = 2 * Real.log (2 / δ) := by rw [Real.log_pow]; norm_num
  have h1_le : 1 ≤ Real.log (2 / δ) / ε := (one_le_div hε).mpr hε_le
  have hnum :
      1 + (2 / ε) * Real.log (2 / δ) + (2 / ε) * Real.log (2 * (Fintype.card ι : ℝ) / δ) ≤
        7 * Real.log (2 / δ) / ε := by
    have hmul : (2 / ε) * Real.log (2 * (Fintype.card ι : ℝ) / δ) ≤
        (2 / ε) * (2 * Real.log (2 / δ)) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    linarith [show (2 / ε) * Real.log (2 / δ) + (2 / ε) * (2 * Real.log (2 / δ)) =
      6 * Real.log (2 / δ) / ε by ring,
      show Real.log (2 / δ) / ε + 6 * Real.log (2 / δ) / ε = 7 * Real.log (2 / δ) / ε by ring]
  calc (1 + (2 / ε) * Real.log (2 / δ) + (2 / ε) * Real.log (2 * (Fintype.card ι : ℝ) / δ)) /
          (Fintype.card ι : ℝ)
      ≤ (7 * Real.log (2 / δ) / ε) / (Fintype.card ι : ℝ) :=
        div_le_div_of_nonneg_right hnum hn_pos.le
    _ = 7 * Real.log (2 / δ) / (ε * (Fintype.card ι : ℝ)) := by rw [div_div]

end Accuracy

end Cslib.Privacy
