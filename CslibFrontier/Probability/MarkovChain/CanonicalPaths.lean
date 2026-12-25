/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MarkovChain.Spectral
public import CslibFrontier.Probability.PMF.Variance
import CslibFrontier.Probability.PMF.Subsingleton
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dirichlet comparison, canonical paths, and multicommodity flow bounds

Comparing the Dirichlet forms of two finite Markov chains `(P, π)` and `(P', π')` transfers
spectral-gap lower bounds from a reference chain `P'` to a target chain `P` ([LevinPeres2017],
Sections 13.3–13.4):

* **Dirichlet & pointwise comparison** ([LevinPeres2017], Lemma 13.18 and Remark 13.19, p. 187 /
  PDF p. 203): `spectralGap_le_mul_of_dirichletForm_le`, `dirichletForm_le_of_pointwise_edge_le`,
  and `spectralGap_le_of_pointwise_edge_le`.
* **Randomized paths / multicommodity flows** (generalizing the unweighted simple-path bound of
  [LevinPeres2017], Corollary 13.23, p. 190 / PDF p. 206, to arbitrary positive edge weights `w`
  and directed walks with edge multiplicities, after Sinclair, 1992):
  `dirichletForm_le_of_randomized_paths` and `spectralGap_comparison_of_randomized_paths`.
* **Deterministic path comparison** (generalizing the unweighted simple-path bound of
  [LevinPeres2017], Theorem 13.20 and `(13.15)`, p. 188 / PDF p. 204, to arbitrary positive edge
  weights `w` and directed walks with edge multiplicities, after Diaconis and Saloff-Coste, 1993):
  `dirichletForm_le_of_weighted_paths`, `spectralGap_comparison_of_paths`, and the unit-weight
  (`w ≡ 1`) form `spectralGap_comparison_of_unweighted_paths`.
* **Canonical paths & lazy mixing time** (generalizing the unweighted simple-path bound of
  [LevinPeres2017], Corollary 13.21, p. 188 / PDF p. 204, combined with [LevinPeres2017],
  Theorem 12.4, p. 163 / PDF p. 179; weighted and conductance-weighted forms after Diaconis and
  Stroock, 1991, and randomized flows after Sinclair, 1992): comparing `P` against `indepChain π`
  yields `variance_le_congestion_mul_dirichletForm`, `inv_congestion_le_spectralGap`,
  `inv_unweighted_congestion_le_spectralGap`,
  `inv_conductanceWeighted_congestion_le_spectralGap`, `inv_flowCongestion_le_spectralGap`, and
  `IsReversible.mixingTime_lazy_le_of_canonicalPaths`.

## Main definitions

* `Cslib.Probability.MarkovChain.IsWalk`, `Cslib.Probability.MarkovChain.walkWeightedLen`:
  head-to-tail connectivity and `w`-weighted length for directed edge lists `List (S × S)`.
* `Cslib.Probability.MarkovChain.indepChain`: the independent (complete-graph) Markov chain
  `x ↦ π`.
* `Cslib.Probability.MarkovChain.pathCongestion`, `Cslib.Probability.MarkovChain.flowCongestion`:
  weighted deterministic-walk and randomized multicommodity-flow edge congestion ratios.

## Main results

* `Cslib.Probability.MarkovChain.sub_eq_sum_of_isWalk`: telescoping identity along a directed walk.
* `Cslib.Probability.MarkovChain.isReversible_indepChain`,
  `Cslib.Probability.MarkovChain.isStationary_indepChain`,
  `Cslib.Probability.MarkovChain.dirichletForm_indepChain`,
  `Cslib.Probability.MarkovChain.spectralGap_indepChain`: reversibility, variance identity, and
  unit spectral gap of `indepChain`.
* `Cslib.Probability.MarkovChain.spectralGap_le_mul_of_dirichletForm_le`,
  `Cslib.Probability.MarkovChain.dirichletForm_le_of_pointwise_edge_le`,
  `Cslib.Probability.MarkovChain.spectralGap_le_of_pointwise_edge_le`: Dirichlet-form and
  pointwise off-diagonal edge comparison ([LevinPeres2017], Lemma 13.18 and Remark 13.19).
* `Cslib.Probability.MarkovChain.dirichletForm_le_of_randomized_paths`,
  `Cslib.Probability.MarkovChain.spectralGap_comparison_of_randomized_paths`: weighted
  multicommodity-flow comparison (generalizing [LevinPeres2017], Corollary 13.23).
* `Cslib.Probability.MarkovChain.dirichletForm_le_of_weighted_paths`,
  `Cslib.Probability.MarkovChain.spectralGap_comparison_of_paths`,
  `Cslib.Probability.MarkovChain.spectralGap_comparison_of_unweighted_paths`: deterministic
  weighted and unit-weight path comparison (generalizing [LevinPeres2017], Theorem 13.20).
* `Cslib.Probability.MarkovChain.variance_le_congestion_mul_dirichletForm`,
  `Cslib.Probability.MarkovChain.inv_congestion_le_spectralGap`,
  `Cslib.Probability.MarkovChain.inv_unweighted_congestion_le_spectralGap`,
  `Cslib.Probability.MarkovChain.inv_conductanceWeighted_congestion_le_spectralGap`,
  `Cslib.Probability.MarkovChain.inv_flowCongestion_le_spectralGap`: canonical-paths Poincaré
  inequality and spectral-gap lower bounds (generalizing [LevinPeres2017], Corollary 13.21 and
  Corollary 13.23; conductance-weighted form after Diaconis and Stroock, 1991).
* `Cslib.Probability.MarkovChain.IsReversible.mixingTime_lazy_le_of_canonicalPaths`: lazy
  mixing-time upper bound via canonical paths ([LevinPeres2017], Theorem 12.4 and
  Corollary 13.21).

## References

* [LevinPeres2017], Section 12.2 (pp. 163-165 / PDF pp. 179-181; Theorem 12.4 statement on p. 163 /
  PDF p. 179, proof on pp. 163-164 / PDF pp. 179-180) and Sections 13.3-13.4 (pp. 185-192 / PDF
  pp. 201-208; specifically Lemma 13.18 and Remark 13.19 on p. 187 / PDF p. 203, Theorem 13.20 and
  Corollary 13.21 statements on p. 188 / PDF p. 204 and proofs on p. 189 / PDF p. 205, and
  Corollary 13.23 on p. 190 / PDF p. 206).
-/

public section

open scoped BigOperators ENNReal Cslib.Probability.PMF

namespace Cslib.Probability.MarkovChain

open Finset Cslib.Probability.PMF

/-! ### Directed walks, telescoping, and Cauchy–Schwarz along paths -/

section Walks

variable {S : Type*}

/-- Head-to-tail connectivity of a directed edge list `es : List (S × S)` from `x` to `y`. -/
@[expose] def IsWalk : List (S × S) → S → S → Prop
  | [], x, y => x = y
  | (u, v) :: es, x, y => u = x ∧ IsWalk es v y

@[simp] theorem isWalk_nil (x y : S) : IsWalk [] x y ↔ x = y := Iff.rfl

@[simp] theorem isWalk_cons (u v : S) (es : List (S × S)) (x y : S) :
    IsWalk ((u, v) :: es) x y ↔ u = x ∧ IsWalk es v y := Iff.rfl

/-- **Telescoping along a walk**: `f x - f y` equals the sum of edge increments `f u - f v`. -/
theorem sub_eq_sum_of_isWalk {es : List (S × S)} {x y : S} (h : IsWalk es x y) (f : S → ℝ) :
    f x - f y = (es.map fun e => f e.1 - f e.2).sum := by
  induction es generalizing x with
  | nil =>
    cases h
    simp
  | cons e es ih =>
    rcases e with ⟨u, v⟩
    rcases h with ⟨rfl, htail⟩
    simp only [List.map_cons, List.sum_cons, ← ih htail]
    ring

/-- The `w`-weighted length `∑_{e ∈ es} w(e)` of a walk `es`. -/
@[expose] def walkWeightedLen (w : S × S → ℝ) (es : List (S × S)) : ℝ := (es.map w).sum

@[simp] theorem walkWeightedLen_nil (w : S × S → ℝ) : walkWeightedLen w [] = 0 := rfl

@[simp] theorem walkWeightedLen_cons (w : S × S → ℝ) (e : S × S) (es : List (S × S)) :
    walkWeightedLen w (e :: es) = w e + walkWeightedLen w es := rfl

@[simp] theorem walkWeightedLen_one (es : List (S × S)) :
    walkWeightedLen (fun _ => (1 : ℝ)) es = es.length := by
  induction es with
  | nil => simp
  | cons _ es ih => simp [ih, add_comm]

private theorem list_map_sum_eq_sum_count {α : Type*} [Fintype α] [DecidableEq α]
    (es : List α) (h : α → ℝ) : (es.map h).sum = ∑ e : α, (es.count e : ℝ) * h e := by
  rw [Finset.sum_list_map_count]
  refine (Finset.sum_subset (subset_univ _) fun e _ he => ?_).trans
    (Finset.sum_congr rfl fun _ _ => nsmul_eq_mul _ _)
  simp [List.count_eq_zero.mpr (mt List.mem_toFinset.mpr he)]

private theorem sq_sub_le_walkWeightedLen_mul_sum [Fintype S] [DecidableEq S]
    {es : List (S × S)} {x y : S} (hwalk : IsWalk es x y) {w : S × S → ℝ}
    (hw : ∀ e ∈ es, 0 < w e) (f : S → ℝ) :
    (f x - f y) ^ 2 ≤
      walkWeightedLen w es * ∑ e : S × S, (es.count e : ℝ) * ((f e.1 - f e.2) ^ 2 / w e) := by
  rw [sub_eq_sum_of_isWalk hwalk f, walkWeightedLen,
    list_map_sum_eq_sum_count es (fun e => f e.1 - f e.2),
    list_map_sum_eq_sum_count es w]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun e _ => ?_) (fun e _ => ?_) (fun e _ => ?_)
  · by_cases he : e ∈ es
    · exact mul_nonneg (Nat.cast_nonneg _) (hw e he).le
    · simp [List.count_eq_zero.mpr he]
  · by_cases he : e ∈ es
    · have := hw e he
      positivity
    · simp [List.count_eq_zero.mpr he]
  · by_cases he : e ∈ es
    · have hwe : w e ≠ 0 := (hw e he).ne'
      exact le_of_eq (by field_simp [hwe])
    · simp [List.count_eq_zero.mpr he]

end Walks

/-! ### Independent comparison chain and variance identity -/

section IndepChain

variable {S : Type*}

/-- The **independent (complete-graph) Markov chain** `x ↦ π` resampling from `π` at each step. -/
def indepChain (π : PMF S) : MarkovChain S := ⟨fun _ => π⟩

@[simp] theorem indepChain_apply (π : PMF S) (x : S) : indepChain π x = π := by rfl

theorem isReversible_indepChain (π : PMF S) : (indepChain π).IsReversible π :=
  fun x y => mul_comm (π x) (π y)

theorem isStationary_indepChain (π : PMF S) : (indepChain π).IsStationary π :=
  (isReversible_indepChain π).isStationary

/-- The Dirichlet form of `indepChain π` coincides with `PMF.variance π`. -/
theorem dirichletForm_indepChain [Fintype S] (π : PMF S) (f : S → ℝ) :
    (indepChain π).dirichletForm π f = PMF.variance π f := by
  rw [(isReversible_indepChain π).dirichletForm_eq_sub, variance_eq_expect_sq_sub_sq]
  sum_ring [PMF.expect, stepOp_apply, indepChain_apply]

/-- On any distribution `π` with nontrivial support, the spectral gap of `indepChain π` is `1`. -/
theorem spectralGap_indepChain [Fintype S] {π : PMF S} (hπ : π.support.Nontrivial) :
    (indepChain π).spectralGap π = 1 := by
  have hvar (f : S → ℝ) (hmean : ∑ x, (π x).toReal * f x = 0) :
      (indepChain π).dirichletForm π f = ∑ x, (π x).toReal * f x ^ 2 := by
    rw [dirichletForm_indepChain, variance, PMF.expect, hmean]
    simp only [sub_zero]
  refine le_antisymm ?_ ((le_spectralGap_iff_of_support_nontrivial hπ).mpr fun f hmean hpos => by
    rw [hvar f hmean, div_self hpos.ne'])
  obtain ⟨⟨f, hmean, hpos⟩⟩ := nonempty_meanZeroPos_of_support_nontrivial hπ
  have hpoinc := (indepChain π).spectralGap_mul_le_dirichletForm π f
  rw [hmean, hvar f hmean] at hpoinc
  simp only [sub_zero] at hpoinc
  exact le_of_mul_le_mul_right (by simpa using hpoinc) hpos

end IndepChain

/-! ### Dirichlet form and pointwise edge comparison (Levin–Peres Lemma 13.18, Remark 13.19) -/

section Comparison

variable {S : Type*} [Fintype S]

private theorem variance_le_mul_of_toReal_le {π π' : PMF S} {B : ℝ}
    (hpi : ∀ x, (π x).toReal ≤ B * (π' x).toReal) (f : S → ℝ) :
    PMF.variance π f ≤ B * PMF.variance π' f := by
  have hmin : PMF.variance π f ≤ PMF.expect π (fun x => (f x - PMF.expect π' f) ^ 2) := by
    rw [expect_sub_sq]
    linarith [sq_nonneg (PMF.expect π f - PMF.expect π' f)]
  refine hmin.trans ?_
  rw [PMF.expect, variance, mul_sum]
  refine sum_le_sum fun x _ => ?_
  calc (π x).toReal * (f x - PMF.expect π' f) ^ 2
      ≤ (B * (π' x).toReal) * (f x - PMF.expect π' f) ^ 2 :=
        mul_le_mul_of_nonneg_right (hpi x) (sq_nonneg _)
    _ = B * ((π' x).toReal * (f x - PMF.expect π' f) ^ 2) := mul_assoc _ _ _

/-- **Dirichlet form comparison for spectral gaps** ([LevinPeres2017], Lemma 13.18, p. 187 /
PDF p. 203): `𝓔'(f) ≤ A · 𝓔(f)` and `π(x) ≤ B · π'(x)` imply `γ' ≤ A · B · γ`. -/
theorem spectralGap_le_mul_of_dirichletForm_le {P P' : MarkovChain S} {π π' : PMF S}
    (hπ : π.support.Nontrivial) {A B : ℝ}
    (hdir : ∀ f : S → ℝ, P'.dirichletForm π' f ≤ A * P.dirichletForm π f)
    (hpi : ∀ x, (π x).toReal ≤ B * (π' x).toReal) :
    P'.spectralGap π' ≤ A * B * P.spectralGap π := by
  have hB : 0 ≤ B := by
    have hsum : ∑ x, (π x).toReal ≤ ∑ x, B * (π' x).toReal := sum_le_sum fun x _ => hpi x
    rw [← mul_sum, sum_toReal, sum_toReal, mul_one] at hsum
    exact zero_le_one.trans hsum
  have hkey (f : S → ℝ) :
      P'.spectralGap π' * PMF.variance π f ≤ A * B * P.dirichletForm π f := by
    calc P'.spectralGap π' * PMF.variance π f
        ≤ P'.spectralGap π' * (B * PMF.variance π' f) :=
          mul_le_mul_of_nonneg_left (variance_le_mul_of_toReal_le hpi f) (P'.spectralGap_nonneg π')
      _ = B * (P'.spectralGap π' * PMF.variance π' f) := by ring
      _ ≤ B * P'.dirichletForm π' f :=
          mul_le_mul_of_nonneg_left (P'.spectralGap_mul_le_dirichletForm π' f) hB
      _ ≤ B * (A * P.dirichletForm π f) := mul_le_mul_of_nonneg_left (hdir f) hB
      _ = A * B * P.dirichletForm π f := by ring
  by_cases hposE : ∃ f : S → ℝ, 0 < P.dirichletForm π f
  · obtain ⟨f₀, hf₀⟩ := hposE
    have hA : 0 ≤ A := nonneg_of_mul_nonneg_left
      ((P'.dirichletForm_nonneg π' f₀).trans (hdir f₀)) hf₀
    rcases (mul_nonneg hA hB).eq_or_lt with h0 | hpos
    · obtain ⟨⟨f, hmean, hpos_f⟩⟩ := nonempty_meanZeroPos_of_support_nontrivial hπ
      have hk := hkey f
      rw [← h0, zero_mul, variance, PMF.expect, hmean] at hk
      simp only [sub_zero] at hk
      rw [← h0, zero_mul]
      nlinarith
    · refine (div_le_iff₀' hpos).mp <|
        (le_spectralGap_iff_of_support_nontrivial hπ).mpr fun f hmean hpos_f => ?_
      rw [le_div_iff₀ hpos_f, div_mul_eq_mul_div, div_le_iff₀ hpos, mul_comm (P.dirichletForm π f)]
      have hk := hkey f
      rw [variance, PMF.expect, hmean] at hk
      simpa only [sub_zero] using hk
  · push Not at hposE
    obtain ⟨⟨f, hmean, hpos_f⟩⟩ := nonempty_meanZeroPos_of_support_nontrivial hπ
    have hE0 : P.dirichletForm π f = 0 := le_antisymm (hposE f) (P.dirichletForm_nonneg π f)
    have hgap0 : P.spectralGap π = 0 := by
      have hpoinc := P.spectralGap_mul_le_dirichletForm π f
      rw [hE0, hmean] at hpoinc
      simp only [sub_zero] at hpoinc
      nlinarith [P.spectralGap_nonneg π]
    have hgap'0 : P'.spectralGap π' = 0 := by
      have hk := hkey f
      rw [hE0, mul_zero, variance, PMF.expect, hmean] at hk
      simp only [sub_zero] at hk
      nlinarith [P'.spectralGap_nonneg π']
    rw [hgap0, hgap'0, mul_zero]

/-- Pointwise off-diagonal edge conductance domination implies Dirichlet form domination. -/
theorem dirichletForm_le_of_pointwise_edge_le {P P' : MarkovChain S} {π π' : PMF S} {A : ℝ}
    (hedge : ∀ x y, x ≠ y → (π' x).toReal * (P' x y).toReal ≤ A * ((π x).toReal * (P x y).toReal))
    (f : S → ℝ) : P'.dirichletForm π' f ≤ A * P.dirichletForm π f := by
  rw [dirichletForm_eq_sum, dirichletForm_eq_sum, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ 1 / 2)
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · exact (mul_le_mul_of_nonneg_right (hedge x y hxy) (sq_nonneg _)).trans_eq (mul_assoc _ _ _)

/-- **Pointwise edge comparison for spectral gaps** ([LevinPeres2017], Remark 13.19, p. 187 /
PDF p. 203): off-diagonal edge domination `π'(x) P'(x, y) ≤ A · π(x) P(x, y)` and
`π(x) ≤ B · π'(x)` imply `γ' ≤ A · B · γ`. -/
theorem spectralGap_le_of_pointwise_edge_le {P P' : MarkovChain S} {π π' : PMF S}
    (hπ : π.support.Nontrivial) {A B : ℝ}
    (hedge : ∀ x y, x ≠ y → (π' x).toReal * (P' x y).toReal ≤ A * ((π x).toReal * (P x y).toReal))
    (hpi : ∀ x, (π x).toReal ≤ B * (π' x).toReal) :
    P'.spectralGap π' ≤ A * B * P.spectralGap π :=
  spectralGap_le_mul_of_dirichletForm_le hπ (dirichletForm_le_of_pointwise_edge_le hedge) hpi

end Comparison

/-! ### Path and multicommodity-flow congestion (Levin–Peres Theorem 13.20, Corollary 13.23) -/

section PathComparison

variable {S : Type*} [Fintype S]

/-- **Weighted edge congestion** of deterministic directed walks `Γ` comparing `(P', π')` to
`(P, π)`, generalizing the unweighted (`w ≡ 1`) simple-path congestion of [LevinPeres2017],
Theorem 13.20 and `(13.15)` (p. 188 / PDF p. 204), to arbitrary positive edge weights `w` and walk
edge multiplicities (after Diaconis and Saloff-Coste, 1993). -/
noncomputable def pathCongestion [DecidableEq S]
    (P P' : MarkovChain S) (π π' : PMF S) (w : S × S → ℝ) (Γ : S → S → List (S × S))
    (e : S × S) : ℝ :=
  (1 / ((π e.1).toReal * (P e.1 e.2).toReal * w e)) *
    ∑ x, ∑ y, (π' x).toReal * (P' x y).toReal * walkWeightedLen w (Γ x y) * ((Γ x y).count e : ℝ)

theorem pathCongestion_eq [DecidableEq S] (P P' : MarkovChain S) (π π' : PMF S)
    (w : S × S → ℝ) (Γ : S → S → List (S × S)) (e : S × S) :
    pathCongestion P P' π π' w Γ e =
      (1 / ((π e.1).toReal * (P e.1 e.2).toReal * w e)) *
        ∑ x, ∑ y, (π' x).toReal * (P' x y).toReal * walkWeightedLen w (Γ x y) *
          ((Γ x y).count e : ℝ) := by
  rfl

/-- **Randomized / multicommodity-flow edge congestion** for finite-index weights `α x y` over
directed walks `Γ x y k`, generalizing the unweighted (`w ≡ 1`) simple-path congestion of
[LevinPeres2017], Corollary 13.23 (p. 190 / PDF p. 206), to arbitrary positive edge weights `w` and
walk edge multiplicities (after Sinclair, 1992). -/
noncomputable def flowCongestion [DecidableEq S] {ι : Type*} [Fintype ι]
    (P P' : MarkovChain S) (π π' : PMF S) (w : S × S → ℝ)
    (α : S → S → ι → ℝ) (Γ : S → S → ι → List (S × S)) (e : S × S) : ℝ :=
  (1 / ((π e.1).toReal * (P e.1 e.2).toReal * w e)) *
    ∑ x, ∑ y, (π' x).toReal * (P' x y).toReal *
      ∑ k : ι, α x y k * walkWeightedLen w (Γ x y k) * ((Γ x y k).count e : ℝ)

theorem flowCongestion_eq [DecidableEq S] {ι : Type*} [Fintype ι]
    (P P' : MarkovChain S) (π π' : PMF S) (w : S × S → ℝ)
    (α : S → S → ι → ℝ) (Γ : S → S → ι → List (S × S)) (e : S × S) :
    flowCongestion P P' π π' w α Γ e =
      (1 / ((π e.1).toReal * (P e.1 e.2).toReal * w e)) *
        ∑ x, ∑ y, (π' x).toReal * (P' x y).toReal *
          ∑ k : ι, α x y k * walkWeightedLen w (Γ x y k) * ((Γ x y k).count e : ℝ) := by
  rfl

theorem flowCongestion_unit [DecidableEq S] (P P' : MarkovChain S) (π π' : PMF S)
    (w : S × S → ℝ) (Γ : S → S → List (S × S)) (e : S × S) :
    flowCongestion P P' π π' w (fun _ _ (_ : Unit) => (1 : ℝ)) (fun x y _ => Γ x y) e =
      pathCongestion P P' π π' w Γ e := by
  simp [flowCongestion_eq, pathCongestion_eq, mul_assoc]

theorem pathCongestion_one [DecidableEq S] (P P' : MarkovChain S) (π π' : PMF S)
    (Γ : S → S → List (S × S)) (e : S × S) :
    pathCongestion P P' π π' (fun _ => 1) Γ e =
      (1 / ((π e.1).toReal * (P e.1 e.2).toReal)) *
        ∑ x, ∑ y, (π' x).toReal * (P' x y).toReal * ((Γ x y).length : ℝ) *
          ((Γ x y).count e : ℝ) := by
  simp [pathCongestion_eq]

theorem pathCongestion_inv_flow [DecidableEq S] (P P' : MarkovChain S) (π π' : PMF S)
    (Γ : S → S → List (S × S)) {e : S × S} (hQ : 0 < (π e.1).toReal * (P e.1 e.2).toReal) :
    pathCongestion P P' π π' (fun e' => ((π e'.1).toReal * (P e'.1 e'.2).toReal)⁻¹) Γ e =
      ∑ x, ∑ y, (π' x).toReal * (P' x y).toReal *
        walkWeightedLen (fun e' => ((π e'.1).toReal * (P e'.1 e'.2).toReal)⁻¹) (Γ x y) *
          ((Γ x y).count e : ℝ) := by
  rw [pathCongestion_eq, mul_inv_cancel₀ hQ.ne', div_one, one_mul]

private theorem sq_sub_le_sum_flow [DecidableEq S] {ι : Type*} [Fintype ι]
    {w : S × S → ℝ} {α : ι → ℝ} {Γ : ι → List (S × S)} {x y : S}
    (hα_nn : ∀ k, 0 ≤ α k) (hα_sum : ∑ k, α k = 1)
    (hwalk : ∀ k, 0 < α k → IsWalk (Γ k) x y) (hw : ∀ k, 0 < α k → ∀ e ∈ Γ k, 0 < w e)
    (f : S → ℝ) :
    (f x - f y) ^ 2 ≤
      ∑ e : S × S, (∑ k : ι, α k * walkWeightedLen w (Γ k) * ((Γ k).count e : ℝ)) *
        ((f e.1 - f e.2) ^ 2 / w e) := by
  calc (f x - f y) ^ 2 = ∑ k, α k * (f x - f y) ^ 2 := by rw [← sum_mul, hα_sum, one_mul]
    _ ≤ ∑ k, ∑ e : S × S, α k * walkWeightedLen w (Γ k) * ((Γ k).count e : ℝ) *
          ((f e.1 - f e.2) ^ 2 / w e) := sum_le_sum fun k _ => by
        rcases (hα_nn k).eq_or_lt with hk0 | hkpos
        · simp [← hk0]
        · exact (mul_le_mul_of_nonneg_left
            (sq_sub_le_walkWeightedLen_mul_sum (hwalk k hkpos) (hw k hkpos) f) hkpos.le).trans_eq
            (by sum_ring)
    _ = _ := by sum_ring

/-- **Dirichlet form comparison via randomized paths / multicommodity flows**, generalizing the
unweighted (`w ≡ 1`) simple-path comparison underlying [LevinPeres2017], Corollary 13.23 (p. 190 /
PDF p. 206), to arbitrary positive edge weights `w` and directed walks with edge multiplicities
(after Sinclair, 1992). -/
theorem dirichletForm_le_of_randomized_paths [DecidableEq S] {ι : Type*} [Fintype ι]
    (P P' : MarkovChain S) (π π' : PMF S) (w : S × S → ℝ)
    (α : S → S → ι → ℝ) (Γ : S → S → ι → List (S × S)) {A : ℝ} (hA : 0 ≤ A)
    (hα_nn : ∀ x y k, 0 < (π' x).toReal * (P' x y).toReal → 0 ≤ α x y k)
    (hα_sum : ∀ x y, 0 < (π' x).toReal * (P' x y).toReal → ∑ k, α x y k = 1)
    (hwalk : ∀ x y k, 0 < (π' x).toReal * (P' x y).toReal → 0 < α x y k → IsWalk (Γ x y k) x y)
    (hw : ∀ x y k, 0 < (π' x).toReal * (P' x y).toReal → 0 < α x y k → ∀ e ∈ Γ x y k, 0 < w e)
    (hQ : ∀ x y k, 0 < (π' x).toReal * (P' x y).toReal → 0 < α x y k →
      ∀ e ∈ Γ x y k, 0 < (π e.1).toReal * (P e.1 e.2).toReal)
    (hcong : ∀ e, (∃ x y k, 0 < (π' x).toReal * (P' x y).toReal ∧ 0 < α x y k ∧ e ∈ Γ x y k) →
      flowCongestion P P' π π' w α Γ e ≤ A)
    (f : S → ℝ) : P'.dirichletForm π' f ≤ A * P.dirichletForm π f := by
  set c : S → S → S × S → ℝ := fun x y e => (π' x).toReal * (P' x y).toReal *
    ∑ k : ι, α x y k * walkWeightedLen w (Γ x y k) * ((Γ x y k).count e : ℝ)
  have hpair (x y : S) : (π' x).toReal * (P' x y).toReal * (f x - f y) ^ 2 ≤
      ∑ e : S × S, c x y e * ((f e.1 - f e.2) ^ 2 / w e) := by
    rcases (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg :
        0 ≤ (π' x).toReal * (P' x y).toReal).eq_or_lt with h0 | hpos
    · simp [c, ← h0]
    · exact (mul_le_mul_of_nonneg_left (sq_sub_le_sum_flow (fun k => hα_nn x y k hpos)
        (hα_sum x y hpos) (fun k => hwalk x y k hpos) (fun k => hw x y k hpos) f)
        hpos.le).trans_eq (by sum_ring [c])
  have hedge (e : S × S) : (∑ x, ∑ y, c x y e) * ((f e.1 - f e.2) ^ 2 / w e) ≤
      A * ((π e.1).toReal * (P e.1 e.2).toReal * (f e.1 - f e.2) ^ 2) := by
    by_cases hused : ∃ x y k, 0 < (π' x).toReal * (P' x y).toReal ∧ 0 < α x y k ∧ e ∈ Γ x y k
    · obtain ⟨x₀, y₀, k₀, hxy₀, hk₀, he₀⟩ := hused
      have hw_pos : 0 < w e := hw x₀ y₀ k₀ hxy₀ hk₀ e he₀
      have hden_pos := mul_pos (hQ x₀ y₀ k₀ hxy₀ hk₀ e he₀) hw_pos
      have hc := hcong e ⟨x₀, y₀, k₀, hxy₀, hk₀, he₀⟩
      rw [flowCongestion_eq, one_div, inv_mul_le_iff₀ hden_pos, mul_comm _ A] at hc
      exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by field_simp [hw_pos.ne'])
    · have hzero : ∑ x, ∑ y, c x y e = 0 := sum_eq_zero fun x _ => sum_eq_zero fun y _ => by
        rcases (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg :
            0 ≤ (π' x).toReal * (P' x y).toReal).eq_or_lt with h0 | hpos
        · simp [c, ← h0]
        · simp only [c]
          rw [sum_eq_zero fun k _ => ?_, mul_zero]
          rcases (hα_nn x y k hpos).eq_or_lt with hk0 | hkpos
          · simp [← hk0]
          · rw [List.count_eq_zero.mpr fun hm => hused ⟨x, y, k, hpos, hkpos, hm⟩]
            simp
      rw [hzero, zero_mul]
      exact mul_nonneg hA
        (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (sq_nonneg _))
  rw [dirichletForm_eq_sum, dirichletForm_eq_sum, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ 1 / 2)
  calc ∑ x, ∑ y, (π' x).toReal * (P' x y).toReal * (f x - f y) ^ 2
      ≤ ∑ x, ∑ y, ∑ e : S × S, c x y e * ((f e.1 - f e.2) ^ 2 / w e) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => hpair x y
    _ = ∑ e : S × S, (∑ x, ∑ y, c x y e) * ((f e.1 - f e.2) ^ 2 / w e) := by sum_ring
    _ ≤ ∑ e : S × S, A * ((π e.1).toReal * (P e.1 e.2).toReal * (f e.1 - f e.2) ^ 2) :=
        sum_le_sum fun e _ => hedge e
    _ = A * ∑ x, ∑ y, (π x).toReal * (P x y).toReal * (f x - f y) ^ 2 := by
        rw [← mul_sum, Fintype.sum_prod_type]

/-- **Spectral-gap comparison via randomized paths / multicommodity flows**, generalizing the
unweighted (`w ≡ 1`) simple-path statement of [LevinPeres2017], Corollary 13.23 (p. 190 /
PDF p. 206), to arbitrary positive edge weights `w` and directed walks with edge multiplicities
(after Sinclair, 1992). -/
theorem spectralGap_comparison_of_randomized_paths [DecidableEq S] {ι : Type*} [Fintype ι]
    (P P' : MarkovChain S) (π π' : PMF S) (hπ : π.support.Nontrivial) (w : S × S → ℝ)
    (α : S → S → ι → ℝ) (Γ : S → S → ι → List (S × S)) {A B : ℝ} (hA : 0 ≤ A)
    (hpi : ∀ x, (π x).toReal ≤ B * (π' x).toReal)
    (hα_nn : ∀ x y k, 0 < (π' x).toReal * (P' x y).toReal → 0 ≤ α x y k)
    (hα_sum : ∀ x y, 0 < (π' x).toReal * (P' x y).toReal → ∑ k, α x y k = 1)
    (hwalk : ∀ x y k, 0 < (π' x).toReal * (P' x y).toReal → 0 < α x y k → IsWalk (Γ x y k) x y)
    (hw : ∀ x y k, 0 < (π' x).toReal * (P' x y).toReal → 0 < α x y k → ∀ e ∈ Γ x y k, 0 < w e)
    (hQ : ∀ x y k, 0 < (π' x).toReal * (P' x y).toReal → 0 < α x y k →
      ∀ e ∈ Γ x y k, 0 < (π e.1).toReal * (P e.1 e.2).toReal)
    (hcong : ∀ e, (∃ x y k, 0 < (π' x).toReal * (P' x y).toReal ∧ 0 < α x y k ∧ e ∈ Γ x y k) →
      flowCongestion P P' π π' w α Γ e ≤ A) :
    P'.spectralGap π' ≤ A * B * P.spectralGap π :=
  spectralGap_le_mul_of_dirichletForm_le hπ
    (dirichletForm_le_of_randomized_paths P P' π π' w α Γ hA hα_nn hα_sum hwalk hw hQ hcong) hpi

/-- **Weighted-path Dirichlet comparison**, generalizing the unweighted (`w ≡ 1`) simple-path
bound in the proof of [LevinPeres2017], Theorem 13.20 (statement p. 188 / PDF p. 204, proof
p. 189 / PDF p. 205), to arbitrary positive
edge weights `w` and directed walks with edge multiplicities (after Diaconis and
Saloff-Coste, 1993). -/
theorem dirichletForm_le_of_weighted_paths [DecidableEq S]
    (P P' : MarkovChain S) (π π' : PMF S) (w : S × S → ℝ) (Γ : S → S → List (S × S))
    {A : ℝ} (hA : 0 ≤ A)
    (hwalk : ∀ x y, 0 < (π' x).toReal * (P' x y).toReal → IsWalk (Γ x y) x y)
    (hw : ∀ x y, 0 < (π' x).toReal * (P' x y).toReal → ∀ e ∈ Γ x y, 0 < w e)
    (hQ : ∀ x y, 0 < (π' x).toReal * (P' x y).toReal →
      ∀ e ∈ Γ x y, 0 < (π e.1).toReal * (P e.1 e.2).toReal)
    (hcong : ∀ e, (∃ x y, 0 < (π' x).toReal * (P' x y).toReal ∧ e ∈ Γ x y) →
      pathCongestion P P' π π' w Γ e ≤ A) (f : S → ℝ) :
    P'.dirichletForm π' f ≤ A * P.dirichletForm π f :=
  dirichletForm_le_of_randomized_paths (ι := Unit) P P' π π' w (fun _ _ _ => 1)
    (fun x y _ => Γ x y) hA (fun _ _ _ _ => zero_le_one) (fun _ _ _ => by simp)
    (fun x y _ hxy _ => hwalk x y hxy) (fun x y _ hxy _ => hw x y hxy)
    (fun x y _ hxy _ => hQ x y hxy)
    (fun e ⟨x, y, _, hxy, _, he⟩ => by
      rw [flowCongestion_unit]
      exact hcong e ⟨x, y, hxy, he⟩) f

/-- **Weighted-path Markov chain comparison theorem**, generalizing the unweighted (`w ≡ 1`)
simple-path statement of [LevinPeres2017], Theorem 13.20 and `(13.15)` (p. 188 / PDF p. 204), to
arbitrary positive edge weights `w` and directed walks with edge multiplicities (after Diaconis and
Saloff-Coste, 1993). -/
theorem spectralGap_comparison_of_paths [DecidableEq S]
    (P P' : MarkovChain S) (π π' : PMF S) (hπ : π.support.Nontrivial)
    (w : S × S → ℝ) (Γ : S → S → List (S × S)) {A B : ℝ} (hA : 0 ≤ A)
    (hpi : ∀ x, (π x).toReal ≤ B * (π' x).toReal)
    (hwalk : ∀ x y, 0 < (π' x).toReal * (P' x y).toReal → IsWalk (Γ x y) x y)
    (hw : ∀ x y, 0 < (π' x).toReal * (P' x y).toReal → ∀ e ∈ Γ x y, 0 < w e)
    (hQ : ∀ x y, 0 < (π' x).toReal * (P' x y).toReal →
      ∀ e ∈ Γ x y, 0 < (π e.1).toReal * (P e.1 e.2).toReal)
    (hcong : ∀ e, (∃ x y, 0 < (π' x).toReal * (P' x y).toReal ∧ e ∈ Γ x y) →
      pathCongestion P P' π π' w Γ e ≤ A) : P'.spectralGap π' ≤ A * B * P.spectralGap π :=
  spectralGap_le_mul_of_dirichletForm_le hπ
    (dirichletForm_le_of_weighted_paths P P' π π' w Γ hA hwalk hw hQ hcong) hpi

/-- **Unweighted path Markov chain comparison theorem** (`w ≡ 1`, [LevinPeres2017], Theorem 13.20
and `(13.15)`, p. 188 / PDF p. 204; Diaconis and Saloff-Coste, 1993), extending simple paths to
arbitrary directed walks via edge multiplicities `count`. -/
theorem spectralGap_comparison_of_unweighted_paths [DecidableEq S]
    (P P' : MarkovChain S) (π π' : PMF S) (hπ : π.support.Nontrivial)
    (Γ : S → S → List (S × S)) {A B : ℝ} (hA : 0 ≤ A)
    (hpi : ∀ x, (π x).toReal ≤ B * (π' x).toReal)
    (hwalk : ∀ x y, 0 < (π' x).toReal * (P' x y).toReal → IsWalk (Γ x y) x y)
    (hQ : ∀ x y, 0 < (π' x).toReal * (P' x y).toReal →
      ∀ e ∈ Γ x y, 0 < (π e.1).toReal * (P e.1 e.2).toReal)
    (hcong : ∀ e, (∃ x y, 0 < (π' x).toReal * (P' x y).toReal ∧ e ∈ Γ x y) →
      (1 / ((π e.1).toReal * (P e.1 e.2).toReal)) *
        ∑ x, ∑ y, (π' x).toReal * (P' x y).toReal * ((Γ x y).length : ℝ) *
          ((Γ x y).count e : ℝ) ≤ A) : P'.spectralGap π' ≤ A * B * P.spectralGap π :=
  spectralGap_comparison_of_paths P P' π π' hπ (fun _ => 1) Γ hA hpi hwalk
    (fun _ _ _ _ _ => zero_lt_one) hQ (fun e he => by
      rw [pathCongestion_one]
      exact hcong e he)

end PathComparison

/-! ### Canonical paths theorem and lazy mixing-time bound (Levin–Peres Corollary 13.21) -/

section CanonicalPaths

variable {S : Type*} [Fintype S]

private theorem pos_of_flowCongestion_le [DecidableEq S] {ι : Type*} [Fintype ι]
    (P : MarkovChain S) (π : PMF S) (hπ : π.support.Nontrivial)
    (w : S × S → ℝ) (α : S → S → ι → ℝ) (Γ : S → S → ι → List (S × S)) {A : ℝ}
    (hα_nn : ∀ x y k, 0 < (π x).toReal * (π y).toReal → 0 ≤ α x y k)
    (hα_sum : ∀ x y, 0 < (π x).toReal * (π y).toReal → ∑ k, α x y k = 1)
    (hwalk : ∀ x y k, 0 < (π x).toReal * (π y).toReal → 0 < α x y k → IsWalk (Γ x y k) x y)
    (hw : ∀ x y k, 0 < (π x).toReal * (π y).toReal → 0 < α x y k → ∀ e ∈ Γ x y k, 0 < w e)
    (hQ : ∀ x y k, 0 < (π x).toReal * (π y).toReal → 0 < α x y k →
      ∀ e ∈ Γ x y k, 0 < (π e.1).toReal * (P e.1 e.2).toReal)
    (hcong : ∀ e, (∃ x y k, 0 < (π x).toReal * (π y).toReal ∧ 0 < α x y k ∧ e ∈ Γ x y k) →
      flowCongestion P (indepChain π) π π w α Γ e ≤ A) : 0 < A := by
  obtain ⟨a, ha, b, hb, hab⟩ := hπ
  have hab_pos : 0 < (π a).toReal * (π b).toReal :=
    mul_pos (ENNReal.toReal_pos ((PMF.mem_support_iff π a).1 ha) (π.apply_ne_top a))
      (ENNReal.toReal_pos ((PMF.mem_support_iff π b).1 hb) (π.apply_ne_top b))
  have ⟨k₀, hk₀⟩ : ∃ k₀, 0 < α a b k₀ := by
    by_contra h
    push Not at h
    have hle : ∑ k, α a b k ≤ 0 := sum_nonpos fun k _ => h k
    linarith [hα_sum a b hab_pos]
  have hne : Γ a b k₀ ≠ [] := fun hnil => by
    have hw0 := hwalk a b k₀ hab_pos hk₀
    rw [hnil, isWalk_nil] at hw0
    exact hab hw0
  obtain ⟨e₀, rest, hcons⟩ := List.exists_cons_of_ne_nil hne
  have he₀ : e₀ ∈ Γ a b k₀ := hcons ▸ List.mem_cons_self
  have hk_nn (x y : S) (hxy : 0 < (π x).toReal * (π y).toReal) (k : ι) :
      0 ≤ α x y k * walkWeightedLen w (Γ x y k) * ((Γ x y k).count e₀ : ℝ) := by
    rcases (hα_nn x y k hxy).eq_or_lt with hk0 | hkpos
    · simp [← hk0]
    · have hlen_nn : 0 ≤ walkWeightedLen w (Γ x y k) := List.sum_nonneg fun r hr => by
        rcases List.mem_map.mp hr with ⟨e, he, rfl⟩
        exact (hw x y k hxy hkpos e he).le
      exact mul_nonneg (mul_nonneg hkpos.le hlen_nn) (Nat.cast_nonneg _)
  have hterm_nn (x y : S) : 0 ≤ (π x).toReal * (π y).toReal *
      ∑ k : ι, α x y k * walkWeightedLen w (Γ x y k) * ((Γ x y k).count e₀ : ℝ) := by
    rcases (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg :
        0 ≤ (π x).toReal * (π y).toReal).eq_or_lt with h0 | hxy
    · simp [← h0]
    · exact mul_nonneg hxy.le (sum_nonneg fun k _ => hk_nn x y hxy k)
  have hlen₀_pos : 0 < walkWeightedLen w (Γ a b k₀) := by
    rw [hcons, walkWeightedLen_cons]
    exact add_pos_of_pos_of_nonneg (hw a b k₀ hab_pos hk₀ e₀ he₀)
      (List.sum_nonneg fun r hr => by
        rcases List.mem_map.mp hr with ⟨e, he, rfl⟩
        exact (hw a b k₀ hab_pos hk₀ e (hcons ▸ List.mem_cons_of_mem e₀ he)).le)
  have hcnt₀_pos : (0 : ℝ) < ((Γ a b k₀).count e₀ : ℝ) :=
    Nat.cast_pos.mpr (List.count_pos_iff.mpr he₀)
  have hinner_pos : 0 < ∑ k : ι, α a b k * walkWeightedLen w (Γ a b k) *
      ((Γ a b k).count e₀ : ℝ) :=
    sum_pos' (fun k _ => hk_nn a b hab_pos k)
      ⟨k₀, mem_univ k₀, mul_pos (mul_pos hk₀ hlen₀_pos) hcnt₀_pos⟩
  have hsum_pos : 0 < ∑ x, ∑ y, (π x).toReal * (π y).toReal *
      ∑ k : ι, α x y k * walkWeightedLen w (Γ x y k) * ((Γ x y k).count e₀ : ℝ) :=
    sum_pos' (fun x _ => sum_nonneg fun y _ => hterm_nn x y)
      ⟨a, mem_univ a, sum_pos' (fun y _ => hterm_nn a y)
        ⟨b, mem_univ b, mul_pos hab_pos hinner_pos⟩⟩
  have hden_pos : 0 < (π e₀.1).toReal * (P e₀.1 e₀.2).toReal * w e₀ :=
    mul_pos (hQ a b k₀ hab_pos hk₀ e₀ he₀) (hw a b k₀ hab_pos hk₀ e₀ he₀)
  have hcong_pos : 0 < flowCongestion P (indepChain π) π π w α Γ e₀ := by
    rw [flowCongestion_eq]
    simpa [indepChain_apply] using mul_pos (one_div_pos.mpr hden_pos) hsum_pos
  exact hcong_pos.trans_le (hcong e₀ ⟨a, b, k₀, hab_pos, hk₀, he₀⟩)

private theorem pos_of_pathCongestion_le [DecidableEq S]
    (P : MarkovChain S) (π : PMF S) (hπ : π.support.Nontrivial)
    (w : S × S → ℝ) (Γ : S → S → List (S × S)) {A : ℝ}
    (hwalk : ∀ x y, 0 < (π x).toReal * (π y).toReal → IsWalk (Γ x y) x y)
    (hw : ∀ x y, 0 < (π x).toReal * (π y).toReal → ∀ e ∈ Γ x y, 0 < w e)
    (hQ : ∀ x y, 0 < (π x).toReal * (π y).toReal →
      ∀ e ∈ Γ x y, 0 < (π e.1).toReal * (P e.1 e.2).toReal)
    (hcong : ∀ e, (∃ x y, 0 < (π x).toReal * (π y).toReal ∧ e ∈ Γ x y) →
      pathCongestion P (indepChain π) π π w Γ e ≤ A) : 0 < A :=
  pos_of_flowCongestion_le (ι := Unit) P π hπ w (fun _ _ _ => 1) (fun x y _ => Γ x y)
    (fun _ _ _ _ => zero_le_one) (fun _ _ _ => by simp)
    (fun x y _ hxy _ => hwalk x y hxy) (fun x y _ hxy _ => hw x y hxy)
    (fun x y _ hxy _ => hQ x y hxy)
    (fun e ⟨x, y, _, hxy, _, he⟩ => by
      rw [flowCongestion_unit]
      exact hcong e ⟨x, y, hxy, he⟩)

/-- **Canonical-paths Poincaré inequality** (`Var_π(f) ≤ A · 𝓔(f)`), generalizing the unweighted
(`w ≡ 1`) simple-path inequality underlying [LevinPeres2017], Corollary 13.21 (p. 188 /
PDF p. 204), to arbitrary positive edge weights `w` and directed walks with edge multiplicities
(after Diaconis and Stroock, 1991, and Sinclair, 1992). -/
theorem variance_le_congestion_mul_dirichletForm [DecidableEq S]
    (P : MarkovChain S) (π : PMF S) (w : S × S → ℝ) (Γ : S → S → List (S × S))
    {A : ℝ} (hA : 0 ≤ A)
    (hwalk : ∀ x y, 0 < (π x).toReal * (π y).toReal → IsWalk (Γ x y) x y)
    (hw : ∀ x y, 0 < (π x).toReal * (π y).toReal → ∀ e ∈ Γ x y, 0 < w e)
    (hQ : ∀ x y, 0 < (π x).toReal * (π y).toReal →
      ∀ e ∈ Γ x y, 0 < (π e.1).toReal * (P e.1 e.2).toReal)
    (hcong : ∀ e, (∃ x y, 0 < (π x).toReal * (π y).toReal ∧ e ∈ Γ x y) →
      pathCongestion P (indepChain π) π π w Γ e ≤ A) (f : S → ℝ) :
    PMF.variance π f ≤ A * P.dirichletForm π f := by
  rw [← dirichletForm_indepChain π f]
  exact dirichletForm_le_of_weighted_paths P (indepChain π) π π w Γ hA hwalk hw hQ hcong f

/-- **Multicommodity-flow spectral-gap lower bound** (`A⁻¹ ≤ P.spectralGap π`), generalizing the
unweighted (`w ≡ 1`) simple-path randomized bound of [LevinPeres2017], Corollary 13.23 (p. 190 /
PDF p. 206), applied to `indepChain π`, to arbitrary positive edge weights `w` and directed walks
with edge multiplicities (after Sinclair, 1992). -/
theorem inv_flowCongestion_le_spectralGap [DecidableEq S] {ι : Type*} [Fintype ι]
    (P : MarkovChain S) (π : PMF S) (hπ : π.support.Nontrivial)
    (w : S × S → ℝ) (α : S → S → ι → ℝ) (Γ : S → S → ι → List (S × S)) {A : ℝ}
    (hα_nn : ∀ x y k, 0 < (π x).toReal * (π y).toReal → 0 ≤ α x y k)
    (hα_sum : ∀ x y, 0 < (π x).toReal * (π y).toReal → ∑ k, α x y k = 1)
    (hwalk : ∀ x y k, 0 < (π x).toReal * (π y).toReal → 0 < α x y k → IsWalk (Γ x y k) x y)
    (hw : ∀ x y k, 0 < (π x).toReal * (π y).toReal → 0 < α x y k → ∀ e ∈ Γ x y k, 0 < w e)
    (hQ : ∀ x y k, 0 < (π x).toReal * (π y).toReal → 0 < α x y k →
      ∀ e ∈ Γ x y k, 0 < (π e.1).toReal * (P e.1 e.2).toReal)
    (hcong : ∀ e, (∃ x y k, 0 < (π x).toReal * (π y).toReal ∧ 0 < α x y k ∧ e ∈ Γ x y k) →
      flowCongestion P (indepChain π) π π w α Γ e ≤ A) : A⁻¹ ≤ P.spectralGap π := by
  have hA : 0 < A := pos_of_flowCongestion_le P π hπ w α Γ hα_nn hα_sum hwalk hw hQ hcong
  have hcmp := spectralGap_comparison_of_randomized_paths P (indepChain π) π π hπ w α Γ
    hA.le (fun x => by rw [one_mul]) hα_nn hα_sum hwalk hw hQ hcong
  rw [spectralGap_indepChain hπ, mul_one] at hcmp
  exact (inv_le_iff_one_le_mul₀' hA).mpr hcmp

/-- **Weighted canonical paths theorem** (`A⁻¹ ≤ P.spectralGap π`), generalizing the unweighted
(`w ≡ 1`) simple-path statement of [LevinPeres2017], Corollary 13.21 (p. 188 / PDF p. 204), to
arbitrary positive edge weights `w` and directed walks with edge multiplicities (after Diaconis and
Stroock, 1991, and Sinclair, 1992). -/
theorem inv_congestion_le_spectralGap [DecidableEq S]
    (P : MarkovChain S) (π : PMF S) (hπ : π.support.Nontrivial)
    (w : S × S → ℝ) (Γ : S → S → List (S × S)) {A : ℝ}
    (hwalk : ∀ x y, 0 < (π x).toReal * (π y).toReal → IsWalk (Γ x y) x y)
    (hw : ∀ x y, 0 < (π x).toReal * (π y).toReal → ∀ e ∈ Γ x y, 0 < w e)
    (hQ : ∀ x y, 0 < (π x).toReal * (π y).toReal →
      ∀ e ∈ Γ x y, 0 < (π e.1).toReal * (P e.1 e.2).toReal)
    (hcong : ∀ e, (∃ x y, 0 < (π x).toReal * (π y).toReal ∧ e ∈ Γ x y) →
      pathCongestion P (indepChain π) π π w Γ e ≤ A) : A⁻¹ ≤ P.spectralGap π :=
  inv_flowCongestion_le_spectralGap (ι := Unit) P π hπ w (fun _ _ _ => 1) (fun x y _ => Γ x y)
    (fun _ _ _ _ => zero_le_one) (fun _ _ _ => by simp)
    (fun x y _ hxy _ => hwalk x y hxy) (fun x y _ hxy _ => hw x y hxy)
    (fun x y _ hxy _ => hQ x y hxy)
    (fun e ⟨x, y, _, hxy, _, he⟩ => by
      rw [flowCongestion_unit]
      exact hcong e ⟨x, y, hxy, he⟩)

/-- **Unit-weight canonical paths theorem** (`w ≡ 1`, [LevinPeres2017], Corollary 13.21, p. 188 /
PDF p. 204; Sinclair, 1992), extending simple paths to arbitrary directed walks via edge
multiplicities `count`. -/
theorem inv_unweighted_congestion_le_spectralGap [DecidableEq S]
    (P : MarkovChain S) (π : PMF S) (hπ : π.support.Nontrivial)
    (Γ : S → S → List (S × S)) {A : ℝ}
    (hwalk : ∀ x y, 0 < (π x).toReal * (π y).toReal → IsWalk (Γ x y) x y)
    (hQ : ∀ x y, 0 < (π x).toReal * (π y).toReal →
      ∀ e ∈ Γ x y, 0 < (π e.1).toReal * (P e.1 e.2).toReal)
    (hcong : ∀ e, (∃ x y, 0 < (π x).toReal * (π y).toReal ∧ e ∈ Γ x y) →
      (1 / ((π e.1).toReal * (P e.1 e.2).toReal)) *
        ∑ x, ∑ y, (π x).toReal * (π y).toReal * ((Γ x y).length : ℝ) *
          ((Γ x y).count e : ℝ) ≤ A) : A⁻¹ ≤ P.spectralGap π :=
  inv_congestion_le_spectralGap P π hπ (fun _ => 1) Γ hwalk
    (fun _ _ _ _ _ => zero_lt_one) hQ (fun e he => by
      rw [pathCongestion_one]
      exact hcong e he)

/-- **Conductance-weighted canonical paths theorem** (Diaconis and Stroock, 1991), specializing
`inv_congestion_le_spectralGap` to inverse-conductance edge weights
`w(e) = (π(e.1) P(e.1, e.2))⁻¹`. -/
theorem inv_conductanceWeighted_congestion_le_spectralGap [DecidableEq S]
    (P : MarkovChain S) (π : PMF S) (hπ : π.support.Nontrivial)
    (Γ : S → S → List (S × S)) {A : ℝ}
    (hwalk : ∀ x y, 0 < (π x).toReal * (π y).toReal → IsWalk (Γ x y) x y)
    (hQ : ∀ x y, 0 < (π x).toReal * (π y).toReal →
      ∀ e ∈ Γ x y, 0 < (π e.1).toReal * (P e.1 e.2).toReal)
    (hcong : ∀ e, (∃ x y, 0 < (π x).toReal * (π y).toReal ∧ e ∈ Γ x y) →
      ∑ x, ∑ y, (π x).toReal * (π y).toReal *
        walkWeightedLen (fun e' => ((π e'.1).toReal * (P e'.1 e'.2).toReal)⁻¹) (Γ x y) *
          ((Γ x y).count e : ℝ) ≤ A) : A⁻¹ ≤ P.spectralGap π :=
  inv_congestion_le_spectralGap P π hπ (fun e => ((π e.1).toReal * (P e.1 e.2).toReal)⁻¹) Γ
    hwalk (fun x y hxy e he => inv_pos.mpr (hQ x y hxy e he)) hQ
    (fun e ⟨x, y, hxy, he⟩ => by
      rw [pathCongestion_inv_flow P (indepChain π) π π Γ (hQ x y hxy e he)]
      exact hcong e ⟨x, y, hxy, he⟩)

/-- **Lazy mixing-time bound from canonical paths**, combining the spectral-gap mixing bound
([LevinPeres2017], Theorem 12.4, p. 163 / PDF p. 179) with the weighted canonical-paths spectral
gap bound (generalizing [LevinPeres2017], Corollary 13.21, p. 188 / PDF p. 204). -/
theorem IsReversible.mixingTime_lazy_le_of_canonicalPaths [DecidableEq S]
    {P : MarkovChain S} {π : PMF S} (hrev : P.IsReversible π)
    {π_min : ℝ} (hpos : 0 < π_min) (hmin : ∀ x, π_min ≤ (π x).toReal)
    (w : S × S → ℝ) (Γ : S → S → List (S × S)) {A : ℝ}
    (hwalk : ∀ x y, 0 < (π x).toReal * (π y).toReal → IsWalk (Γ x y) x y)
    (hw : ∀ x y, 0 < (π x).toReal * (π y).toReal → ∀ e ∈ Γ x y, 0 < w e)
    (hQ : ∀ x y, 0 < (π x).toReal * (π y).toReal →
      ∀ e ∈ Γ x y, 0 < (π e.1).toReal * (P e.1 e.2).toReal)
    (hcong : ∀ e, (∃ x y, 0 < (π x).toReal * (π y).toReal ∧ e ∈ Γ x y) →
      pathCongestion P (indepChain π) π π w Γ e ≤ A) {ε : ℝ} (hε : 0 < ε) :
    P.lazy.mixingTime π ε ≤
      (⌈(2 * A) * ((1 / 2) * Real.log (1 / π_min) + Real.log (1 / (2 * ε)))⌉₊ : ℕ) := by
  rcases subsingleton_or_nontrivial S with hsub | hnt
  · refine (P.lazy.mixingTime_le_of_distToStationary_le (t := 0) (P.lazy.distToStationary_le π
      (fun x => ?_) hε.le)).trans (Nat.cast_le.mpr (Nat.zero_le _))
    simpa [PMF.eq_of_subsingleton π (PMF.pure x)] using hε.le
  · have hπ_nz : ∀ x, π x ≠ 0 := fun x hx0 => by
      have := hmin x
      rw [hx0, ENNReal.toReal_zero] at this
      linarith
    obtain ⟨a, b, hab⟩ := exists_pair_ne S
    have hsupp : π.support.Nontrivial :=
      ⟨a, (PMF.mem_support_iff π a).2 (hπ_nz a), b, (PMF.mem_support_iff π b).2 (hπ_nz b), hab⟩
    have hA : 0 < A := pos_of_pathCongestion_le P π hsupp w Γ hwalk hw hQ hcong
    have hgap := inv_congestion_le_spectralGap P π hsupp w Γ hwalk hw hQ hcong
    have hlazy_lb : (2 * A)⁻¹ ≤ P.lazy.absSpectralGap π := by
      rw [hrev.absSpectralGap_lazy hπ_nz, mul_inv]
      linarith
    have hlazy_pos : 0 < P.lazy.absSpectralGap π := lt_of_lt_of_le (by positivity) hlazy_lb
    have hinv : (P.lazy.absSpectralGap π)⁻¹ ≤ 2 * A := by
      simpa using inv_anti₀ (by positivity : (0 : ℝ) < (2 * A)⁻¹) hlazy_lb
    refine (hrev.lazy.mixingTime_le_of_absSpectralGap_pos hpos hmin hlazy_pos hε).trans ?_
    set L := (1 / 2) * Real.log (1 / π_min) + Real.log (1 / (2 * ε))
    rcases le_or_gt L 0 with hL | hL
    · rw [Nat.ceil_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hlazy_pos.le) hL)]
      exact zero_le
    · exact ENat.natCast_le_natCast.mpr (Nat.ceil_mono (mul_le_mul_of_nonneg_right hinv hL.le))

end CanonicalPaths

/-! ### Concrete tightness witnesses -/

-- Tightness on the 2-state `Bool` flip chain: unweighted canonical paths give congestion
-- `ρ = 1 / 2`, hence `2 ≤ γ`, matching `IsReversible.spectralGap_le_two` so `γ = 2 = ρ⁻¹`.
private example :
    (⟨fun b => PMF.pure (!b)⟩ : MarkovChain Bool).spectralGap (PMF.uniformOfFintype Bool) = 2 := by
  let P : MarkovChain Bool := ⟨fun b => PMF.pure (!b)⟩
  let π := PMF.uniformOfFintype Bool
  let Γ : Bool → Bool → List (Bool × Bool) := fun x y => if x = y then [] else [(x, y)]
  have hrev : P.IsReversible π := fun x y => by
    cases x <;> cases y <;> simp [P, π, PMF.uniformOfFintype_apply]
  have hsupp : π.support.Nontrivial :=
    ⟨false, by simp [π, PMF.mem_support_iff, PMF.uniformOfFintype_apply],
      true, by simp [π, PMF.mem_support_iff, PMF.uniformOfFintype_apply], by decide⟩
  have hmem : ∀ x y e, e ∈ Γ x y → e = (false, true) ∨ e = (true, false) := by decide
  have hwalk : ∀ x y, 0 < (π x).toReal * (π y).toReal → IsWalk (Γ x y) x y := fun x y _ => by
    cases x <;> cases y <;> simp [Γ]
  have hQ : ∀ x y, 0 < (π x).toReal * (π y).toReal →
      ∀ e ∈ Γ x y, 0 < (π e.1).toReal * (P e.1 e.2).toReal := fun x y _ e he => by
    rcases hmem x y e he with rfl | rfl <;> simp [π, P, PMF.uniformOfFintype_apply]
  have hcong : ∀ e, (∃ x y, 0 < (π x).toReal * (π y).toReal ∧ e ∈ Γ x y) →
      (1 / ((π e.1).toReal * (P e.1 e.2).toReal)) *
        ∑ x, ∑ y, (π x).toReal * (π y).toReal * ((Γ x y).length : ℝ) *
          ((Γ x y).count e : ℝ) ≤ (1 / 2 : ℝ) := by
    rintro e ⟨x, y, _, he⟩
    rcases hmem x y e he with rfl | rfl <;>
      simp [π, P, Γ, PMF.uniformOfFintype_apply]
  have hlb := inv_unweighted_congestion_le_spectralGap P π hsupp Γ hwalk hQ hcong
  norm_num at hlb
  exact le_antisymm hrev.spectralGap_le_two hlb

-- Canonical-paths lower bound on the 3-vertex path chain `Fin 3` with endpoint holding loops:
-- congestion `ρ = 2` yields `1 / 2 ≤ P.spectralGap (PMF.uniformOfFintype (Fin 3))`.
private example :
    (1 / 2 : ℝ) ≤
      (⟨fun x : Fin 3 => (PMF.uniformOfFintype Bool).map fun b =>
        if x = 0 then (if b then 0 else 1)
        else if x = 1 then (if b then 0 else 2)
        else if b then 1 else 2⟩ : MarkovChain (Fin 3)).spectralGap
          (PMF.uniformOfFintype (Fin 3)) := by
  let P : MarkovChain (Fin 3) :=
    ⟨fun x => (PMF.uniformOfFintype Bool).map fun b =>
      if x = 0 then (if b then 0 else 1)
      else if x = 1 then (if b then 0 else 2)
      else if b then 1 else 2⟩
  let π := PMF.uniformOfFintype (Fin 3)
  let Γ : Fin 3 → Fin 3 → List (Fin 3 × Fin 3) := fun x y =>
    if x = 0 ∧ y = 1 then [(0, 1)]
    else if x = 1 ∧ y = 0 then [(1, 0)]
    else if x = 1 ∧ y = 2 then [(1, 2)]
    else if x = 2 ∧ y = 1 then [(2, 1)]
    else if x = 0 ∧ y = 2 then [(0, 1), (1, 2)]
    else if x = 2 ∧ y = 0 then [(2, 1), (1, 0)]
    else []
  have hP (x y : Fin 3) : (P x y).toReal =
      if (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨
          (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨ (x = 2 ∧ y = 2) then 1 / 2 else 0 := by
    fin_cases x <;> fin_cases y <;>
      simp [P, PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
  have hsupp : π.support.Nontrivial :=
    ⟨0, by simp [π, PMF.mem_support_iff, PMF.uniformOfFintype_apply],
      1, by simp [π, PMF.mem_support_iff, PMF.uniformOfFintype_apply], by decide⟩
  have hmem : ∀ x y e, e ∈ Γ x y →
      e = (0, 1) ∨ e = (1, 0) ∨ e = (1, 2) ∨ e = (2, 1) := by decide
  have hwalk : ∀ x y, 0 < (π x).toReal * (π y).toReal → IsWalk (Γ x y) x y := fun x y _ => by
    fin_cases x <;> fin_cases y <;> simp [Γ]
  have hQ : ∀ x y, 0 < (π x).toReal * (π y).toReal →
      ∀ e ∈ Γ x y, 0 < (π e.1).toReal * (P e.1 e.2).toReal := fun x y _ e he => by
    rcases hmem x y e he with rfl | rfl | rfl | rfl <;>
      simp [π, hP, PMF.uniformOfFintype_apply]
  have hcong : ∀ e, (∃ x y, 0 < (π x).toReal * (π y).toReal ∧ e ∈ Γ x y) →
      (1 / ((π e.1).toReal * (P e.1 e.2).toReal)) *
        ∑ x, ∑ y, (π x).toReal * (π y).toReal * ((Γ x y).length : ℝ) *
          ((Γ x y).count e : ℝ) ≤ (2 : ℝ) := by
    rintro e ⟨x, y, _, he⟩
    rcases hmem x y e he with rfl | rfl | rfl | rfl <;>
      simp [π, hP, Γ, PMF.uniformOfFintype_apply, Fin.sum_univ_three] <;>
      norm_num
  have hlb := inv_unweighted_congestion_le_spectralGap P π hsupp Γ hwalk hQ hcong
  norm_num at hlb
  exact hlb

end Cslib.Probability.MarkovChain
