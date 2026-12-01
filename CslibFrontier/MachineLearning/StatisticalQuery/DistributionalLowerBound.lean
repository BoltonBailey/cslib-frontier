/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.MachineLearning.StatisticalQuery.VStatValid
public import CslibFrontier.Probability.PMF
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distributional Statistical Dimension and `MVSTAT` / `1-MSTAT` Lower Bounds

Defines the discrimination norm $\kappa_2(\mathcal{D}, D)$, distributional statistical dimension
$\mathrm{SDN}(\mathcal{B}(\mathcal{D}, D), \kappa)$, and the statistical query oracles `VSTAT`,
`MVSTAT`, and `1-MSTAT` over finite probability distributions (`PMF X`), and proves adaptive
randomized query-complexity lower bounds for distinguishing a reference distribution $D$ from a
family $\mathcal{D}$.

## Main definitions

* `Cslib.MachineLearning.StatisticalQuery.pmfL2Norm`, `avgAbsDiff`,
  `discNorm`: $L^2(D)$-normalized discrimination norm $\kappa_2(\mathcal{D}, D)$
  (built on `pmfExpect` from `VStatValid.lean`).
* `Cslib.MachineLearning.StatisticalQuery.HasStatDimAtLeast`, `statDim`: distributional
  statistical dimension in `ℕ∞`.
* `Cslib.MachineLearning.StatisticalQuery.mvstatProb`, `MVStatValid`, `IsValidMVStatOracle`:
  subset-event probability and `MVSTAT` validity predicate applying the shared `vstatTol`
  tolerance from `VStatValid.lean` to `mvstatProb L D h Z`.
* `Cslib.MachineLearning.StatisticalQuery.DetMVStatAlg`, `DetOneMStatAlg`: adaptive
  deterministic decision trees for `MVSTAT` and `1-MSTAT`.

## Main results

* `Cslib.MachineLearning.StatisticalQuery.discNorm_le_iff`,
  `le_statDim_of_hasStatDimAtLeast`, `hasStatDimAtLeast_of_le_statDim`: characterization of
  discrimination norm and statistical dimension.
* `Cslib.MachineLearning.StatisticalQuery.mvstat_query_lower_bound_of_statDim`:
  any randomized $q$-query `MVSTAT(1 / (12 κ² L), L)` algorithm distinguishing $D$ from
  $\mathcal{D}$ with probability at least $2/3$ satisfies $q \ge d / (3 L)$.
* `Cslib.MachineLearning.StatisticalQuery.oneMStat_query_lower_bound_of_statDim`:
  any randomized $m$-query `1-MSTAT(L)` algorithm distinguishing $D$ from $\mathcal{D}$ with
  probability at least $2/3$ satisfies $m \cdot L \ge \min(d, 1 / \kappa^2) / 144$.

## Provenance, Variance Convention, and Oracle Quantification

* **Sources**: follows Feldman, Perkins, and Vempala [FeldmanPerkinsVempala2018], *On the
  Complexity of Random Satisfiability Problems with Planted Solutions* (SIAM J. Comput. 47(4),
  1294–1338, 2018): §7.1 introduces the distributional statistical dimension $\mathrm{SDN}$ and
  `VSTAT`, and §7.2 (Theorems 7.3 and 7.6) gives the multivalued `MVSTAT` and `1-MSTAT` lower
  bounds. The Lean theorems formalize finite-domain decision versions with explicit constants
  rather than the asymptotic source statements.
* **Variance convention**: `MVStatValid` applies the shared Bernoulli-variance tolerance
  `vstatTol` ($\max(1/t, \sqrt{p(1 - p)/t})$, from `VStatValid.lean`) directly to the
  subset-event probability `mvstatProb L D h Z` for each $Z \in \mathcal{S}$ (see `VStat.lean` for
  the single-query Bernoulli predicate `vstatBernoulliValid` and its comparison with the
  true-variance `vstatValid` model).
* **Oracle quantification**: `mvstat_query_lower_bound_of_statDim` quantifies universally over
  adaptive randomized `MVSTAT` decision trees (convex combinations of deterministic trees
  `DetMVStatAlg`) that succeed with probability $\ge 2/3$ against every valid deterministic
  answer function `IsValidMVStatOracle`. By contrast, `oneMStat_query_lower_bound_of_statDim`
  evaluates randomized `1-MSTAT` decision trees via `DetOneMStatAlg.acceptProb D`, where the
  sampling law on each query is determined directly by the distribution `D` rather than
  quantifying over external answer functions.
-/

public section

namespace Cslib.MachineLearning.StatisticalQuery

open Finset Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### Discrimination norm $\kappa_2$ and Statistical Dimension $\mathrm{SDN}$ -/

/-- $L^2(D)$-norm $\|h\|_D = \sqrt{\mathbb{E}_{x \sim D}[h(x)^2]}$. -/
@[expose] noncomputable def pmfL2Norm {X : Type*} [Fintype X] (D : PMF X) (h : X → ℝ) : ℝ :=
  Real.sqrt (pmfExpect D (fun x ↦ h x ^ 2))

theorem pmfL2Norm_nonneg {X : Type*} [Fintype X] (D : PMF X) (h : X → ℝ) :
    0 ≤ pmfL2Norm D h :=
  Real.sqrt_nonneg _

theorem pmfL2Norm_sq {X : Type*} [Fintype X] (D : PMF X) (h : X → ℝ) :
    pmfL2Norm D h ^ 2 = pmfExpect D (fun x ↦ h x ^ 2) :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))

theorem pmfL2Norm_eq_one_iff {X : Type*} [Fintype X] (D : PMF X) (h : X → ℝ) :
    pmfL2Norm D h = 1 ↔ pmfExpect D (fun x ↦ h x ^ 2) = 1 :=
  ⟨fun hh ↦ by rw [← pmfL2Norm_sq, hh, one_pow], fun hsq ↦ by rw [pmfL2Norm, hsq, Real.sqrt_one]⟩

/-- Expectation of a scaled indicator function under a finite distribution. -/
theorem pmfExpect_ite_const {X : Type*} [Fintype X] (D : PMF X) (p : X → Prop) [DecidablePred p]
    (c : ℝ) :
    pmfExpect D (fun x ↦ if p x then c else 0) =
      (∑ x : X, if p x then (D x).toReal else 0) * c := by
  rw [pmfExpect, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : p x <;> simp [hx]

/-- Average distinguishing bias $\mathbb{E}_{D' \sim \mathcal{D}}[|\mathbb{E}_{D'}[h] -
\mathbb{E}_D[h]|]$ for a finite family $\mathcal{D}$ of distributions. -/
@[expose] noncomputable def avgAbsDiff {X : Type*} [Fintype X] (𝒟 : Finset (PMF X)) (D : PMF X)
    (h : X → ℝ) : ℝ :=
  (∑ D' ∈ 𝒟, |pmfExpect D' h - pmfExpect D h|) / (𝒟.card : ℝ)

theorem avgAbsDiff_nonneg {X : Type*} [Fintype X] (𝒟 : Finset (PMF X)) (D : PMF X) (h : X → ℝ) :
    0 ≤ avgAbsDiff 𝒟 D h :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)

theorem lt_avgAbsDiff_iff {X : Type*} [Fintype X] {𝒟 : Finset (PMF X)} (h𝒟 : 𝒟.Nonempty)
    (D : PMF X) (h : X → ℝ) {c : ℝ} :
    c < avgAbsDiff 𝒟 D h ↔ c * (𝒟.card : ℝ) < ∑ D' ∈ 𝒟, |pmfExpect D' h - pmfExpect D h| :=
  lt_div_iff₀ (Nat.cast_pos.mpr h𝒟.card_pos)

/-- The discrimination norm $\kappa_2(\mathcal{D}, D) = \sup_{\|h\|_D = 1}
\mathbb{E}_{D' \sim \mathcal{D}}[|\mathbb{E}_{D'}[h] - \mathbb{E}_D[h]|]$. -/
noncomputable def discNorm {X : Type*} [Fintype X] (𝒟 : Finset (PMF X)) (D : PMF X) : ℝ :=
  sSup {v : ℝ | ∃ h : X → ℝ, pmfL2Norm D h = 1 ∧ v = avgAbsDiff 𝒟 D h}

/-- Every PMF on a finite type admits a query function of unit $L^2(D)$-norm (the constant `1`). -/
theorem discNorm_set_nonempty {X : Type*} [Fintype X] (𝒟 : Finset (PMF X)) (D : PMF X) :
    {v : ℝ | ∃ h : X → ℝ, pmfL2Norm D h = 1 ∧ v = avgAbsDiff 𝒟 D h}.Nonempty := by
  refine ⟨avgAbsDiff 𝒟 D (fun _ ↦ 1), fun _ ↦ 1, ?_, rfl⟩
  simp [pmfL2Norm, pmfExpect_const]

/-- Cauchy–Schwarz bound for a single distribution `D'` whose support lies in `D.support`. -/
theorem abs_pmfExpect_sub_le_of_support {X : Type*} [Fintype X] {D D' : PMF X}
    (hsupp : D'.support ⊆ D.support) (h : X → ℝ) :
    |pmfExpect D' h - pmfExpect D h| ≤
      Real.sqrt
          (∑ x : X, if D x = 0 then 0 else ((D' x).toReal - (D x).toReal) ^ 2 / (D x).toReal) *
        pmfL2Norm D h := by
  have hdiff : pmfExpect D' h - pmfExpect D h =
      ∑ x : X, ((D' x).toReal - (D x).toReal) * h x := by
    simp only [pmfExpect, ← Finset.sum_sub_distrib, sub_mul]
  rw [hdiff]
  let a : X → ℝ := fun x ↦
    if D x = 0 then 0 else ((D' x).toReal - (D x).toReal) / Real.sqrt (D x).toReal
  let b : X → ℝ := fun x ↦ Real.sqrt (D x).toReal * h x
  have hterm (x : X) : ((D' x).toReal - (D x).toReal) * h x = a x * b x := by
    by_cases hx : D x = 0
    · have hx' : D' x = 0 := by
        by_contra hne
        have hmemD' : x ∈ D'.support := by simpa [PMF.mem_support_iff] using hne
        have hmemD : x ∈ D.support := hsupp hmemD'
        have hDne : D x ≠ 0 := by simpa [PMF.mem_support_iff] using hmemD
        exact hDne hx
      simp [a, b, hx, hx']
    · have hpos : 0 < (D x).toReal :=
        ENNReal.toReal_pos hx (PMF.apply_ne_top D x)
      have hsq : Real.sqrt (D x).toReal ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      simp only [a, b, hx, ↓reduceIte]
      field_simp [hsq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have ha2 : ∑ x : X, a x ^ 2 =
      ∑ x : X, if D x = 0 then 0 else ((D' x).toReal - (D x).toReal) ^ 2 / (D x).toReal := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : D x = 0
    · simp [a, hx]
    · simp only [a, hx, ↓reduceIte, div_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  have hb2 : ∑ x : X, b x ^ 2 = pmfExpect D (fun x ↦ h x ^ 2) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [b, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  have hsum_eq : ∑ x : X, ((D' x).toReal - (D x).toReal) * h x = ∑ x : X, a x * b x :=
    Finset.sum_congr rfl fun x _ ↦ hterm x
  rw [hsum_eq, pmfL2Norm, ← ha2, ← hb2, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Real.abs_le_sqrt hcs

/-- When every distribution in `𝒟` is supported inside `D.support`, the discrimination-norm set is
bounded above. -/
theorem discNorm_set_bddAbove {X : Type*} [Fintype X] {𝒟 : Finset (PMF X)} {D : PMF X}
    (hsupp : ∀ D' ∈ 𝒟, D'.support ⊆ D.support) :
    BddAbove {v : ℝ | ∃ h : X → ℝ, pmfL2Norm D h = 1 ∧ v = avgAbsDiff 𝒟 D h} := by
  let B : ℝ := (∑ D' ∈ 𝒟, Real.sqrt (∑ x : X,
    if D x = 0 then 0 else ((D' x).toReal - (D x).toReal) ^ 2 / (D x).toReal)) / (𝒟.card : ℝ)
  refine ⟨B, ?_⟩
  rintro v ⟨h, hh, rfl⟩
  unfold avgAbsDiff
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun D' hD' ↦ ?_
  have hle := abs_pmfExpect_sub_le_of_support (hsupp D' hD') h
  simpa [hh] using hle

/-- Characterization of `discNorm 𝒟 D ≤ κ` when `𝒟` is supported inside `D.support`. -/
theorem discNorm_le_iff {X : Type*} [Fintype X] {𝒟 : Finset (PMF X)} {D : PMF X}
    (hsupp : ∀ D' ∈ 𝒟, D'.support ⊆ D.support) {κ : ℝ} :
    discNorm 𝒟 D ≤ κ ↔ ∀ h : X → ℝ, pmfL2Norm D h = 1 → avgAbsDiff 𝒟 D h ≤ κ := by
  rw [discNorm, csSup_le_iff (discNorm_set_bddAbove hsupp) (discNorm_set_nonempty 𝒟 D)]
  constructor
  · exact fun hb h hh ↦ hb _ ⟨h, hh, rfl⟩
  · rintro hb _ ⟨h, hh, rfl⟩; exact hb h hh

/-- Upper bound on `avgAbsDiff` by `discNorm` for any unit-$L^2(D)$ query function. -/
theorem avgAbsDiff_le_discNorm {X : Type*} [Fintype X] {𝒟 : Finset (PMF X)} {D : PMF X}
    (hsupp : ∀ D' ∈ 𝒟, D'.support ⊆ D.support) {h : X → ℝ} (hh : pmfL2Norm D h = 1) :
    avgAbsDiff 𝒟 D h ≤ discNorm 𝒟 D :=
  le_csSup (discNorm_set_bddAbove hsupp) ⟨h, hh, rfl⟩

/-- Witness predicate for statistical dimension at least `d`: there exists a nonempty finite subset
$\mathcal{D}_D \subseteq \mathcal{D}$ such that every nonempty $\mathcal{D}' \subseteq
\mathcal{D}_D$ with $|\mathcal{D}'| \ge |\mathcal{D}_D| / d$ satisfies
$\kappa_2(\mathcal{D}', D) \le \kappa$. -/
@[expose] def HasStatDimAtLeast {X : Type*} [Fintype X] (𝒟 : Set (PMF X)) (D : PMF X) (κ : ℝ)
    (d : ℕ) : Prop :=
  1 ≤ d ∧ ∃ 𝒟₀ : Finset (PMF X), (𝒟₀ : Set (PMF X)) ⊆ 𝒟 ∧ 𝒟₀.Nonempty ∧
    ∀ 𝒟' : Finset (PMF X), 𝒟' ⊆ 𝒟₀ → 𝒟'.Nonempty →
      (𝒟₀.card : ℝ) / (d : ℝ) ≤ (𝒟'.card : ℝ) → discNorm 𝒟' D ≤ κ

/-- Statistical dimension $\mathrm{SDN}(\mathcal{B}(\mathcal{D}, D), \kappa) \in \mathbb{N}_\infty$
(in `ℕ∞`, so unbounded cases yield `⊤` rather than truncating to `0`). -/
noncomputable def statDim {X : Type*} [Fintype X] (𝒟 : Set (PMF X)) (D : PMF X) (κ : ℝ) : ℕ∞ :=
  sSup {d : ℕ∞ | ∃ n : ℕ, d = (n : ℕ∞) ∧ HasStatDimAtLeast 𝒟 D κ n}

/-- Any witness of `HasStatDimAtLeast 𝒟 D κ d` establishes `(d : ℕ∞) ≤ statDim 𝒟 D κ`. -/
theorem le_statDim_of_hasStatDimAtLeast {X : Type*} [Fintype X] {𝒟 : Set (PMF X)} {D : PMF X}
    {κ : ℝ} {d : ℕ} (h : HasStatDimAtLeast 𝒟 D κ d) :
    (d : ℕ∞) ≤ statDim 𝒟 D κ :=
  le_sSup ⟨d, rfl, h⟩

/-- Downward monotonicity of `HasStatDimAtLeast` in `d`. -/
theorem HasStatDimAtLeast.mono {X : Type*} [Fintype X] {𝒟 : Set (PMF X)} {D : PMF X}
    {κ : ℝ} {d₁ d₂ : ℕ} (h : HasStatDimAtLeast 𝒟 D κ d₂) (hd1 : 1 ≤ d₁) (hle : d₁ ≤ d₂) :
    HasStatDimAtLeast 𝒟 D κ d₁ :=
  let ⟨_, 𝒟₀, hsub, hne, hdisc⟩ := h
  ⟨hd1, 𝒟₀, hsub, hne, fun 𝒟' h𝒟' h𝒟'ne hcard ↦ hdisc 𝒟' h𝒟' h𝒟'ne <|
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (by exact_mod_cast hle)).trans hcard⟩

/-- Extracting a concrete witness `HasStatDimAtLeast 𝒟 D κ d` from `(d : ℕ∞) ≤ statDim 𝒟 D κ`. -/
theorem hasStatDimAtLeast_of_le_statDim {X : Type*} [Fintype X] {𝒟 : Set (PMF X)} {D : PMF X}
    {κ : ℝ} {d : ℕ} (hd : 1 ≤ d) (h : (d : ℕ∞) ≤ statDim 𝒟 D κ) :
    HasStatDimAtLeast 𝒟 D κ d := by
  by_contra hnot
  have hub : statDim 𝒟 D κ ≤ ((d - 1 : ℕ) : ℕ∞) := sSup_le fun _ ⟨n, hEq, hn⟩ ↦ hEq ▸
    Nat.cast_le.mpr (by by_contra hge; exact hnot (hn.mono hd (by omega)))
  have hnat : d ≤ d - 1 := Nat.cast_le.mp (h.trans hub)
  omega


/-! ### Statistical query oracles: `VSTAT`, `MVSTAT`, and `1-MSTAT` -/

/-- Event probability $p_Z = \Pr_{x \sim D}[h(x) \in Z]$ for an $L$-valued query
$h : X \to \mathrm{Fin}\,L$ and subset $Z \subseteq \mathrm{Fin}\,L$. -/
@[expose] noncomputable def mvstatProb {X : Type*} [Fintype X] (L : ℕ) (D : PMF X) (h : X → Fin L)
    (Z : Finset (Fin L)) : ℝ :=
  ∑ x : X, if h x ∈ Z then (D x).toReal else 0

theorem mvstatProb_nonneg {X : Type*} [Fintype X] (L : ℕ) (D : PMF X) (h : X → Fin L)
    (Z : Finset (Fin L)) : 0 ≤ mvstatProb L D h Z :=
  Finset.sum_nonneg fun x _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

theorem mvstatProb_le_one {X : Type*} [Fintype X] (L : ℕ) (D : PMF X) (h : X → Fin L)
    (Z : Finset (Fin L)) : mvstatProb L D h Z ≤ 1 := by
  calc mvstatProb L D h Z
      ≤ ∑ x : X, (D x).toReal :=
        Finset.sum_le_sum fun x _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
    _ = 1 := Cslib.Probability.PMF.sum_toReal D

theorem mvstatProb_compl {X : Type*} [Fintype X] (L : ℕ) (D : PMF X) (h : X → Fin L)
    (Z : Finset (Fin L)) : mvstatProb L D h Zᶜ = 1 - mvstatProb L D h Z := by
  have hsum : mvstatProb L D h Z + mvstatProb L D h Zᶜ = 1 := by
    rw [mvstatProb, mvstatProb, ← Finset.sum_add_distrib]
    have hterm (x : X) :
        (if h x ∈ Z then (D x).toReal else 0) + (if h x ∈ Zᶜ then (D x).toReal else 0) =
          (D x).toReal := by
      by_cases hx : h x ∈ Z <;> simp [hx]
    simp_rw [hterm]
    exact Cslib.Probability.PMF.sum_toReal D
  linarith

theorem mvstatProb_eq_sum_singleton {X : Type*} [Fintype X] (L : ℕ) (D : PMF X) (h : X → Fin L)
    (Z : Finset (Fin L)) :
    mvstatProb L D h Z = ∑ ℓ ∈ Z, mvstatProb L D h {ℓ} := by
  simp only [mvstatProb, Finset.mem_singleton]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [Finset.sum_ite_eq]

theorem sum_mvstatProb_singleton {X : Type*} [Fintype X] (L : ℕ) (D : PMF X) (h : X → Fin L) :
    ∑ ℓ : Fin L, mvstatProb L D h {ℓ} = 1 := by
  rw [← mvstatProb_eq_sum_singleton]
  simp only [mvstatProb, Finset.mem_univ, ↓reduceIte]
  exact Cslib.Probability.PMF.sum_toReal D

theorem mvstatProb_eq_zero_of_support {X : Type*} [Fintype X] {L : ℕ} {D D' : PMF X}
    (hsupp : D'.support ⊆ D.support) (h : X → Fin L) (Z : Finset (Fin L))
    (h0 : mvstatProb L D h Z = 0) : mvstatProb L D' h Z = 0 := by
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hx : h x ∈ Z
  · have hD0 : (D x).toReal = 0 := by
      have hnonneg : ∀ y ∈ (Finset.univ : Finset X),
          0 ≤ if h y ∈ Z then (D y).toReal else 0 := fun y _ ↦ by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
      have hx0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h0 x (Finset.mem_univ x)
      simpa [hx] using hx0
    have hDx : D x = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).mp hD0 with h1 | h2
      · exact h1
      · exact absurd h2 (PMF.apply_ne_top D x)
    have hD'x : D' x = 0 := by
      by_contra hne
      have hmemD' : x ∈ D'.support := by simpa [PMF.mem_support_iff] using hne
      have hmemD : x ∈ D.support := hsupp hmemD'
      have hDne : D x ≠ 0 := by simpa [PMF.mem_support_iff] using hmemD
      exact hDne hDx
    simp [hx, hD'x]
  · simp [hx]

/-- Validity of an `MVSTAT(t, L)` oracle response `v : Fin L → ℝ` for query `(h, 𝒮)` under
distribution `D`. -/
@[expose] def MVStatValid {X : Type*} [Fintype X] (t : ℝ) (L : ℕ) (D : PMF X) (h : X → Fin L)
    (𝒮 : Finset (Finset (Fin L))) (v : Fin L → ℝ) : Prop :=
  ∀ Z ∈ 𝒮, |(∑ ℓ ∈ Z, v ℓ) - mvstatProb L D h Z| ≤ vstatTol (mvstatProb L D h Z) t

/-- The vector of exact singleton probabilities `ℓ ↦ mvstatProb L D h {ℓ}` is a valid
`MVSTAT(t, L)` response for its own distribution `D` whenever `0 ≤ t`. -/
theorem mvstatValid_self {X : Type*} [Fintype X] {t : ℝ} (ht : 0 ≤ t) (L : ℕ) (D : PMF X)
    (h : X → Fin L) (𝒮 : Finset (Finset (Fin L))) :
    MVStatValid t L D h 𝒮 (fun ℓ ↦ mvstatProb L D h {ℓ}) := by
  intro Z _
  rw [← mvstatProb_eq_sum_singleton L D h Z, sub_self, abs_zero]
  exact le_trans (by positivity : (0 : ℝ) ≤ 1 / t) (le_max_left _ _)

/-- An `MVSTAT(t, L)` oracle is valid for `D` if it returns a valid vector for every query
`(h, 𝒮)`. -/
@[expose] def IsValidMVStatOracle {X : Type*} [Fintype X] (t : ℝ) (L : ℕ) (D : PMF X)
    (O : (X → Fin L) → Finset (Finset (Fin L)) → (Fin L → ℝ)) : Prop :=
  ∀ h 𝒮, MVStatValid t L D h 𝒮 (O h 𝒮)

/-- Adaptive deterministic `q`-query `MVSTAT` algorithm (decision tree of depth `q`). -/
inductive DetMVStatAlg (X : Type*) (L : ℕ) : ℕ → Type _ where
  | decide : Bool → DetMVStatAlg X L 0
  | query {q : ℕ} (h : X → Fin L) (𝒮 : Finset (Finset (Fin L)))
      (next : (Fin L → ℝ) → DetMVStatAlg X L q) : DetMVStatAlg X L (q + 1)

/-- Output of a deterministic `MVSTAT` algorithm when interacting with oracle `O`. -/
@[expose] def DetMVStatAlg.run {X : Type*} {L : ℕ}
    (O : (X → Fin L) → Finset (Finset (Fin L)) → (Fin L → ℝ)) :
    ∀ {q : ℕ}, DetMVStatAlg X L q → Bool
  | 0, .decide b => b
  | _ + 1, .query h 𝒮 next => (next (O h 𝒮)).run O

/-- Adaptive deterministic `m`-query `1-MSTAT(L)` algorithm (decision tree of depth `m` where each
query `h : X → Fin L` receives a fresh sample `h(x)` for `x ~ D`). -/
inductive DetOneMStatAlg (X : Type*) (L : ℕ) : ℕ → Type _ where
  | decide : Bool → DetOneMStatAlg X L 0
  | query {m : ℕ} (h : X → Fin L) (next : Fin L → DetOneMStatAlg X L m) :
      DetOneMStatAlg X L (m + 1)

/-- Acceptance probability of a deterministic `1-MSTAT(L)` algorithm interacting with distribution
`D`. -/
@[expose] noncomputable def DetOneMStatAlg.acceptProb {X : Type*} [Fintype X] {L : ℕ}
    (D : PMF X) : ∀ {m : ℕ}, DetOneMStatAlg X L m → ℝ
  | 0, .decide b => if b then 1 else 0
  | _ + 1, .query h next => ∑ ℓ : Fin L, mvstatProb L D h {ℓ} * (next ℓ).acceptProb D

/-! ### Core bad-set and tolerance lemmas for `HasStatDimAtLeast` -/

/-- For a single query `h : X → Fin L` and bin `ℓ`, the set of distributions in `𝒟₀` where
$|p'_\ell - p_\ell| > \kappa \sqrt{p_\ell}$ has size strictly less than $|\mathcal{D}_0| / d$. -/
private noncomputable def binBadSet {X : Type*} [Fintype X] {L : ℕ} (𝒟₀ : Finset (PMF X))
    (D : PMF X) (κ : ℝ) (h : X → Fin L) (ℓ : Fin L) : Finset (PMF X) := by
  classical
  exact 𝒟₀.filter fun D' ↦
    0 < mvstatProb L D h {ℓ} ∧
      κ * Real.sqrt (mvstatProb L D h {ℓ}) <
        |mvstatProb L D' h {ℓ} - mvstatProb L D h {ℓ}|

/-- Total bad set $B(h) = \bigcup_{\ell \in \mathrm{Fin}\,L} B_\ell(h)$ for query `h`. -/
private noncomputable def queryBadSet {X : Type*} [Fintype X] {L : ℕ} (𝒟₀ : Finset (PMF X))
    (D : PMF X) (κ : ℝ) (h : X → Fin L) : Finset (PMF X) := by
  classical
  exact Finset.univ.biUnion fun ℓ : Fin L ↦ binBadSet 𝒟₀ D κ h ℓ

private theorem card_binBadSet_lt {X : Type*} [Fintype X] {L : ℕ}
    {𝒟₀ : Finset (PMF X)} {D : PMF X} {κ : ℝ} {d : ℕ}
    (hd1 : 1 ≤ d) (h𝒟₀ne : 𝒟₀.Nonempty)
    (hsupp : ∀ D' ∈ 𝒟₀, D'.support ⊆ D.support)
    (hsd : ∀ 𝒟' : Finset (PMF X), 𝒟' ⊆ 𝒟₀ → 𝒟'.Nonempty →
      (𝒟₀.card : ℝ) / (d : ℝ) ≤ (𝒟'.card : ℝ) → discNorm 𝒟' D ≤ κ)
    (h : X → Fin L) (ℓ : Fin L) :
    ((binBadSet 𝒟₀ D κ h ℓ).card : ℝ) < (𝒟₀.card : ℝ) / (d : ℝ) := by
  by_contra hge
  push Not at hge
  have hpos : (0 : ℝ) < (𝒟₀.card : ℝ) / (d : ℝ) :=
    div_pos (Nat.cast_pos.mpr h𝒟₀ne.card_pos) (Nat.cast_pos.mpr (by omega))
  have hBne : (binBadSet 𝒟₀ D κ h ℓ).Nonempty := by
    rw [Finset.ne_empty_iff_nonempty.symm]
    intro hempty
    rw [hempty, Finset.card_empty, Nat.cast_zero] at hge
    linarith
  have hBsub : binBadSet 𝒟₀ D κ h ℓ ⊆ 𝒟₀ := by
    intro D' hD'
    classical
    exact (Finset.mem_filter.mp hD').1
  have hBne' := hBne
  obtain ⟨D₁, hD₁⟩ := hBne'
  have hp_pos : 0 < mvstatProb L D h {ℓ} := by
    classical
    exact (Finset.mem_filter.mp hD₁).2.1
  let g : X → ℝ := fun x ↦ if h x = ℓ then (Real.sqrt (mvstatProb L D h {ℓ}))⁻¹ else 0
  have hgnorm : pmfL2Norm D g = 1 := by
    rw [pmfL2Norm_eq_one_iff]
    have hsq_fn : (fun x : X ↦ g x ^ 2) =
        fun x ↦ if h x = ℓ then (mvstatProb L D h {ℓ})⁻¹ else 0 := by
      funext x
      by_cases hx : h x = ℓ <;> simp [g, hx, inv_pow, Real.sq_sqrt hp_pos.le]
    rw [hsq_fn, pmfExpect_ite_const]
    have hprob_eq : (∑ x : X, if h x = ℓ then (D x).toReal else 0) = mvstatProb L D h {ℓ} := by
      simp [mvstatProb]
    rw [hprob_eq, mul_inv_cancel₀ hp_pos.ne']
  have hdisc := hsd (binBadSet 𝒟₀ D κ h ℓ) hBsub hBne hge
  have havg_le : avgAbsDiff (binBadSet 𝒟₀ D κ h ℓ) D g ≤ κ :=
    (avgAbsDiff_le_discNorm (fun D' hD' ↦ hsupp D' (hBsub hD')) hgnorm).trans hdisc
  have hexp_diff (D' : PMF X) :
      pmfExpect D' g - pmfExpect D g =
        (mvstatProb L D' h {ℓ} - mvstatProb L D h {ℓ}) / Real.sqrt (mvstatProb L D h {ℓ}) := by
    have h1 (P : PMF X) : pmfExpect P g =
        mvstatProb L P h {ℓ} / Real.sqrt (mvstatProb L D h {ℓ}) := by
      rw [pmfExpect_ite_const, div_eq_mul_inv]
      simp [mvstatProb]
    rw [h1 D', h1 D, sub_div]
  have hstrict : κ < avgAbsDiff (binBadSet 𝒟₀ D κ h ℓ) D g := by
    rw [lt_avgAbsDiff_iff hBne]
    calc κ * ((binBadSet 𝒟₀ D κ h ℓ).card : ℝ)
        = ∑ _D' ∈ binBadSet 𝒟₀ D κ h ℓ, κ := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ < ∑ D' ∈ binBadSet 𝒟₀ D κ h ℓ, |pmfExpect D' g - pmfExpect D g| := by
          refine Finset.sum_lt_sum_of_nonempty hBne fun D' hD' ↦ ?_
          rw [hexp_diff D', abs_div, abs_of_pos (Real.sqrt_pos.mpr hp_pos),
            lt_div_iff₀ (Real.sqrt_pos.mpr hp_pos)]
          classical
          exact (Finset.mem_filter.mp hD').2.2
  linarith

private theorem card_queryBadSet_le {X : Type*} [Fintype X] {L : ℕ}
    {𝒟₀ : Finset (PMF X)} {D : PMF X} {κ : ℝ} {d : ℕ}
    (hd1 : 1 ≤ d) (h𝒟₀ne : 𝒟₀.Nonempty)
    (hsupp : ∀ D' ∈ 𝒟₀, D'.support ⊆ D.support)
    (hsd : ∀ 𝒟' : Finset (PMF X), 𝒟' ⊆ 𝒟₀ → 𝒟'.Nonempty →
      (𝒟₀.card : ℝ) / (d : ℝ) ≤ (𝒟'.card : ℝ) → discNorm 𝒟' D ≤ κ)
    (h : X → Fin L) :
    ((queryBadSet 𝒟₀ D κ h).card : ℝ) ≤ (L : ℝ) * ((𝒟₀.card : ℝ) / (d : ℝ)) := by
  classical
  have hcard : (queryBadSet 𝒟₀ D κ h).card ≤ ∑ ℓ : Fin L, (binBadSet 𝒟₀ D κ h ℓ).card :=
    Finset.card_biUnion_le
  calc ((queryBadSet 𝒟₀ D κ h).card : ℝ)
      ≤ ∑ ℓ : Fin L, ((binBadSet 𝒟₀ D κ h ℓ).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _ℓ : Fin L, (𝒟₀.card : ℝ) / (d : ℝ) :=
        Finset.sum_le_sum fun ℓ _ ↦ (card_binBadSet_lt hd1 h𝒟₀ne hsupp hsd h ℓ).le
    _ = (L : ℝ) * ((𝒟₀.card : ℝ) / (d : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Off the bad set `queryBadSet`, every bin satisfies
$|p'_\ell - p_\ell| \le \kappa \sqrt{p_\ell}$. -/
private theorem abs_mvstatProb_sub_le_of_notMem_bad {X : Type*} [Fintype X] {L : ℕ}
    {𝒟₀ : Finset (PMF X)} {D D' : PMF X} {κ : ℝ}
    (hD' : D' ∈ 𝒟₀) (hsupp : D'.support ⊆ D.support)
    (h : X → Fin L) (hnot : D' ∉ queryBadSet 𝒟₀ D κ h) (ℓ : Fin L) :
    |mvstatProb L D' h {ℓ} - mvstatProb L D h {ℓ}| ≤
      κ * Real.sqrt (mvstatProb L D h {ℓ}) := by
  classical
  have hnot_ℓ : D' ∉ binBadSet 𝒟₀ D κ h ℓ := fun hmem ↦
    hnot (Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_univ _, hmem⟩)
  by_cases hp0 : mvstatProb L D h {ℓ} = 0
  · have hp'0 := mvstatProb_eq_zero_of_support hsupp h {ℓ} hp0
    simp [hp0, hp'0]
  · have hp_pos : 0 < mvstatProb L D h {ℓ} :=
      lt_of_le_of_ne (mvstatProb_nonneg L D h {ℓ}) (Ne.symm hp0)
    by_contra hgt
    push Not at hgt
    exact hnot_ℓ (Finset.mem_filter.mpr ⟨hD', hp_pos, hgt⟩)

/-- Off `queryBadSet`, the reference probability vector `ℓ ↦ mvstatProb L D h {ℓ}` is a valid
`MVSTAT(1 / (12 κ² L), L)` response for `D'`. -/
private theorem mvstatValid_ref_of_notMem_bad {X : Type*} [Fintype X] {L : ℕ} (hL : 1 ≤ L)
    {𝒟₀ : Finset (PMF X)} {D D' : PMF X} {κ : ℝ} (hκ : 0 < κ)
    (hD' : D' ∈ 𝒟₀) (hsupp : D'.support ⊆ D.support)
    (h : X → Fin L) (hnot : D' ∉ queryBadSet 𝒟₀ D κ h) (𝒮 : Finset (Finset (Fin L))) :
    MVStatValid (1 / (12 * κ ^ 2 * (L : ℝ))) L D' h 𝒮 (fun ℓ ↦ mvstatProb L D h {ℓ}) := by
  intro Z _
  set t : ℝ := 1 / (12 * κ ^ 2 * (L : ℝ))
  set δ : ℝ := κ * Real.sqrt (L : ℝ)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδpos : 0 < δ := mul_pos hκ (Real.sqrt_pos.mpr hLpos)
  have hinv_t : 1 / t = 12 * δ ^ 2 := by
    dsimp only [t, δ]
    rw [one_div_one_div, mul_pow, Real.sq_sqrt hLpos.le]
    ring
  have hsub_bound (W : Finset (Fin L)) :
      |mvstatProb L D h W - mvstatProb L D' h W| ≤ δ * Real.sqrt (mvstatProb L D h W) := by
    conv_lhs =>
      rw [mvstatProb_eq_sum_singleton L D h W, mvstatProb_eq_sum_singleton L D' h W,
        ← Finset.sum_sub_distrib]
    have h1 : |∑ ℓ ∈ W, (mvstatProb L D h {ℓ} - mvstatProb L D' h {ℓ})| ≤
        ∑ ℓ ∈ W, κ * Real.sqrt (mvstatProb L D h {ℓ}) := by
      calc |∑ ℓ ∈ W, (mvstatProb L D h {ℓ} - mvstatProb L D' h {ℓ})|
          ≤ ∑ ℓ ∈ W, |mvstatProb L D h {ℓ} - mvstatProb L D' h {ℓ}| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ ℓ ∈ W, κ * Real.sqrt (mvstatProb L D h {ℓ}) := by
            refine Finset.sum_le_sum fun ℓ _ ↦ ?_
            rw [abs_sub_comm]
            exact abs_mvstatProb_sub_le_of_notMem_bad hD' hsupp h hnot ℓ
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq W (fun _ ↦ (1 : ℝ))
      (fun ℓ ↦ Real.sqrt (mvstatProb L D h {ℓ}))
    have hsum_sqrt : ∑ ℓ ∈ W, Real.sqrt (mvstatProb L D h {ℓ}) ≤
        Real.sqrt (L : ℝ) * Real.sqrt (mvstatProb L D h W) := by
      have hsq : (∑ ℓ ∈ W, Real.sqrt (mvstatProb L D h {ℓ})) ^ 2 ≤
          (L : ℝ) * mvstatProb L D h W := by
        have hWle : (W.card : ℝ) ≤ (L : ℝ) := by
          have hW : W.card ≤ L := by simpa [Fintype.card_fin] using Finset.card_le_univ W
          exact_mod_cast hW
        have h1sq : (∑ ℓ ∈ W, (1 : ℝ) * Real.sqrt (mvstatProb L D h {ℓ})) ^ 2 =
            (∑ ℓ ∈ W, Real.sqrt (mvstatProb L D h {ℓ})) ^ 2 := by simp
        have h2sq : ∑ ℓ ∈ W, (Real.sqrt (mvstatProb L D h {ℓ})) ^ 2 = mvstatProb L D h W := by
          rw [mvstatProb_eq_sum_singleton]
          refine Finset.sum_congr rfl fun ℓ _ ↦ Real.sq_sqrt (mvstatProb_nonneg L D h {ℓ})
        rw [h1sq, h2sq] at hcs
        simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
        exact hcs.trans (mul_le_mul_of_nonneg_right hWle (mvstatProb_nonneg L D h W))
      have hnonneg : 0 ≤ ∑ ℓ ∈ W, Real.sqrt (mvstatProb L D h {ℓ}) :=
        Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
      rw [← Real.sqrt_mul hLpos.le]
      exact (Real.sqrt_sq hnonneg).symm.trans_le (Real.sqrt_le_sqrt hsq)
    rw [← Finset.mul_sum] at h1
    exact h1.trans (by
      calc κ * ∑ ℓ ∈ W, Real.sqrt (mvstatProb L D h {ℓ})
          ≤ κ * (Real.sqrt (L : ℝ) * Real.sqrt (mvstatProb L D h W)) :=
            mul_le_mul_of_nonneg_left hsum_sqrt hκ.le
        _ = δ * Real.sqrt (mvstatProb L D h W) := by ring)
  set p := mvstatProb L D h Z
  set p' := mvstatProb L D' h Z
  have hp0 : 0 ≤ p := mvstatProb_nonneg L D h Z
  have hp1 : p ≤ 1 := mvstatProb_le_one L D h Z
  have hp'0 : 0 ≤ p' := mvstatProb_nonneg L D' h Z
  have hp'1 : p' ≤ 1 := mvstatProb_le_one L D' h Z
  have hZ_eq : (∑ ℓ ∈ Z, mvstatProb L D h {ℓ}) = p := (mvstatProb_eq_sum_singleton L D h Z).symm
  rw [hZ_eq]
  have hdiff_p : |p - p'| ≤ δ * Real.sqrt p := hsub_bound Z
  have hdiff_1p : |p - p'| ≤ δ * Real.sqrt (1 - p) := by
    have hcompl := hsub_bound Zᶜ
    rw [mvstatProb_compl, mvstatProb_compl] at hcompl
    have heq : |(1 - p) - (1 - p')| = |p - p'| := by
      rw [show (1 - p) - (1 - p') = -(p - p') by ring, abs_neg]
    rwa [heq] at hcompl
  set a : ℝ := min p (1 - p)
  set b : ℝ := min p' (1 - p')
  have ha0 : 0 ≤ a := le_min hp0 (by linarith)
  have hb0 : 0 ≤ b := le_min hp'0 (by linarith)
  have hb_half : b ≤ 1 / 2 := by
    rcases le_total p' (1 - p') with hle | hle
    · rw [show b = p' from min_eq_left hle]; linarith
    · rw [show b = 1 - p' from min_eq_right hle]; linarith
  have hdiff_a : |p - p'| ≤ δ * Real.sqrt a := by
    rcases le_total p (1 - p) with hle | hle
    · rwa [show a = p from min_eq_left hle]
    · rwa [show a = 1 - p from min_eq_right hle]
  have hlip : |a - b| ≤ |p - p'| := by
    dsimp only [a, b]
    have h1 : p - p' ≤ |p - p'| := le_abs_self _
    have h2 : -(p - p') ≤ |p - p'| := neg_le_abs _
    rcases le_total p (1 - p) with hp_le | hp_le <;>
      rcases le_total p' (1 - p') with hp'_le | hp'_le
    · rw [min_eq_left hp_le, min_eq_left hp'_le]
    · rw [min_eq_left hp_le, min_eq_right hp'_le, abs_le]
      constructor <;> linarith
    · rw [min_eq_right hp_le, min_eq_left hp'_le, abs_le]
      constructor <;> linarith
    · rw [min_eq_right hp_le, min_eq_right hp'_le]
      rw [show (1 - p) - (1 - p') = -(p - p') by ring, abs_neg]
  unfold vstatTol
  by_cases ha_small : a ≤ 16 * δ ^ 2
  · refine le_trans ?_ (le_max_left _ _)
    rw [hinv_t]
    have hsq : Real.sqrt a ≤ 4 * δ := by
      calc Real.sqrt a ≤ Real.sqrt ((4 * δ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 4 * δ := Real.sqrt_sq (by positivity)
    calc |p - p'| ≤ δ * Real.sqrt a := hdiff_a
      _ ≤ δ * (4 * δ) := mul_le_mul_of_nonneg_left hsq hδpos.le
      _ ≤ 12 * δ ^ 2 := by nlinarith
  · refine le_trans ?_ (le_max_right _ _)
    have ha_big : 16 * δ ^ 2 < a := lt_of_not_ge ha_small
    have ha_pos : 0 < a := lt_of_le_of_lt (by positivity) ha_big
    have hsqrt_gt : 4 * δ < Real.sqrt a := by
      have h1 : (4 * δ) ^ 2 < a := by nlinarith
      have h2 := Real.sqrt_lt_sqrt (sq_nonneg _) h1
      rwa [Real.sqrt_sq (by positivity)] at h2
    have hdiff_lt : |p - p'| < a / 4 := by
      have : δ * Real.sqrt a < (Real.sqrt a / 4) * Real.sqrt a :=
        mul_lt_mul_of_pos_right (by linarith) (Real.sqrt_pos.mpr ha_pos)
      have hsq : (Real.sqrt a / 4) * Real.sqrt a = a / 4 := by
        rw [div_mul_eq_mul_div, Real.mul_self_sqrt ha0]
      linarith
    have hb_ge : 3 / 4 * a ≤ b := by
      have : a - b ≤ |a - b| := le_abs_self _
      linarith
    have hprod_ge : b / 2 ≤ p' * (1 - p') := by
      have hprod_eq : p' * (1 - p') = b * (1 - b) := by
        rcases le_total p' (1 - p') with hle | hle
        · rw [show b = p' from min_eq_left hle]
        · rw [show b = 1 - p' from min_eq_right hle]; ring
      rw [hprod_eq]
      nlinarith
    have hvar_ge : |p - p'| ^ 2 ≤ p' * (1 - p') / t := by
      have hdiv_eq : p' * (1 - p') / t = p' * (1 - p') * (12 * δ ^ 2) := by
        rw [div_eq_mul_inv, ← one_div, hinv_t]
      rw [hdiv_eq]
      have h1 : |p - p'| ^ 2 ≤ δ ^ 2 * a := by
        have := pow_le_pow_left₀ (abs_nonneg _) hdiff_a 2
        rwa [mul_pow, Real.sq_sqrt ha0] at this
      nlinarith
    exact (Real.sqrt_sq (abs_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hvar_ge)

/-! ### `MVSTAT` query lower bound from statistical dimension -/

/-- Union of bad sets along the reference-oracle execution path of a deterministic `MVSTAT` tree. -/
private noncomputable def DetMVStatAlg.refBadSet {X : Type*} [Fintype X] [DecidableEq (PMF X)]
    {L : ℕ} (𝒟₀ : Finset (PMF X)) (D : PMF X) (κ : ℝ) :
    ∀ {q : ℕ}, DetMVStatAlg X L q → Finset (PMF X)
  | 0, .decide _ => ∅
  | _ + 1, .query h _ next =>
    queryBadSet 𝒟₀ D κ h ∪ (next (fun ℓ ↦ mvstatProb L D h {ℓ})).refBadSet 𝒟₀ D κ

private theorem DetMVStatAlg.card_refBadSet_le {X : Type*} [Fintype X] [DecidableEq (PMF X)]
    {L : ℕ} {𝒟₀ : Finset (PMF X)} {D : PMF X} {κ : ℝ} {d : ℕ}
    (hd1 : 1 ≤ d) (h𝒟₀ne : 𝒟₀.Nonempty)
    (hsupp : ∀ D' ∈ 𝒟₀, D'.support ⊆ D.support)
    (hsd : ∀ 𝒟' : Finset (PMF X), 𝒟' ⊆ 𝒟₀ → 𝒟'.Nonempty →
      (𝒟₀.card : ℝ) / (d : ℝ) ≤ (𝒟'.card : ℝ) → discNorm 𝒟' D ≤ κ) :
    ∀ {q : ℕ} (alg : DetMVStatAlg X L q),
      ((alg.refBadSet 𝒟₀ D κ).card : ℝ) ≤ (q : ℝ) * (L : ℝ) * ((𝒟₀.card : ℝ) / (d : ℝ))
  | 0, .decide _ => by simp [DetMVStatAlg.refBadSet]
  | q + 1, .query h _ next => by
    simp only [DetMVStatAlg.refBadSet]
    have hunion : (queryBadSet 𝒟₀ D κ h ∪
          (next (fun ℓ ↦ mvstatProb L D h {ℓ})).refBadSet 𝒟₀ D κ).card ≤
        (queryBadSet 𝒟₀ D κ h).card +
          ((next (fun ℓ ↦ mvstatProb L D h {ℓ})).refBadSet 𝒟₀ D κ).card :=
      Finset.card_union_le _ _
    have h1 := card_queryBadSet_le hd1 h𝒟₀ne hsupp hsd h
    have h2 := DetMVStatAlg.card_refBadSet_le hd1 h𝒟₀ne hsupp hsd
      (next (fun ℓ ↦ mvstatProb L D h {ℓ}))
    have hcast : ((queryBadSet 𝒟₀ D κ h ∪
          (next (fun ℓ ↦ mvstatProb L D h {ℓ})).refBadSet 𝒟₀ D κ).card : ℝ) ≤
        ((queryBadSet 𝒟₀ D κ h).card : ℝ) +
          (((next (fun ℓ ↦ mvstatProb L D h {ℓ})).refBadSet 𝒟₀ D κ).card : ℝ) := by
      exact_mod_cast hunion
    push_cast
    linarith

private theorem DetMVStatAlg.run_eq_ref_of_notMem_refBadSet {X : Type*} [Fintype X]
    [DecidableEq (PMF X)] {L : ℕ} (𝒟₀ : Finset (PMF X)) (D D' : PMF X) (κ : ℝ) :
    ∀ {q : ℕ} (alg : DetMVStatAlg X L q),
      D' ∉ alg.refBadSet 𝒟₀ D κ →
      alg.run (fun h _ ↦
        if D' ∈ queryBadSet 𝒟₀ D κ h then fun ℓ ↦ mvstatProb L D' h {ℓ}
        else fun ℓ ↦ mvstatProb L D h {ℓ}) =
      alg.run (fun h _ ↦ fun ℓ ↦ mvstatProb L D h {ℓ})
  | 0, .decide _, _ => rfl
  | _ + 1, .query h 𝒮 next, hnot => by
    simp only [DetMVStatAlg.refBadSet, Finset.mem_union, not_or] at hnot
    simp only [DetMVStatAlg.run, hnot.1, ↓reduceIte]
    exact DetMVStatAlg.run_eq_ref_of_notMem_refBadSet 𝒟₀ D D' κ
      (next (fun ℓ ↦ mvstatProb L D h {ℓ})) hnot.2

/-- **Distributional `MVSTAT` query lower bound from statistical dimension**:
if $\mathrm{SDN}(\mathcal{B}(\mathcal{D}, D), \kappa) \ge d$ (witnessed by `HasStatDimAtLeast`
with support inside $D.\mathrm{support}$), $L \ge 1$, and $\kappa > 0$, then any randomized
$q$-query algorithm accessing `MVSTAT(1 / (12 κ² L), L)` that distinguishes $D$ from $\mathcal{D}$
with success probability at least $2/3$ requires $q \ge d / (3 L)$. -/
theorem mvstat_query_lower_bound_of_statDim {X : Type*} [Fintype X] {L q d : ℕ}
    {𝒟 : Set (PMF X)} {D : PMF X} {κ : ℝ} (hκ : 0 < κ) (hL : 1 ≤ L)
    (hsupp : ∀ D' ∈ 𝒟, D'.support ⊆ D.support)
    (hsd : HasStatDimAtLeast 𝒟 D κ d)
    {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (A : Ω → DetMVStatAlg X L q)
    (href : ∀ O, IsValidMVStatOracle (1 / (12 * κ ^ 2 * (L : ℝ))) L D O →
      (2 / 3 : ℝ) ≤ ∑ ω : Ω, if (A ω).run O = false then (μ ω).toReal else 0)
    (hplanted : ∀ D' ∈ 𝒟, ∀ O, IsValidMVStatOracle (1 / (12 * κ ^ 2 * (L : ℝ))) L D' O →
      (2 / 3 : ℝ) ≤ ∑ ω : Ω, if (A ω).run O = true then (μ ω).toReal else 0) :
    (d : ℝ) / (3 * (L : ℝ)) ≤ (q : ℝ) := by
  classical
  obtain ⟨hd1, 𝒟₀, h𝒟₀sub, h𝒟₀ne, h𝒟₀bound⟩ := hsd
  have hsupp0 : ∀ D' ∈ 𝒟₀, D'.support ⊆ D.support := fun D' hD' ↦ hsupp D' (h𝒟₀sub hD')
  let t : ℝ := 1 / (12 * κ ^ 2 * (L : ℝ))
  let O_ref : (X → Fin L) → Finset (Finset (Fin L)) → (Fin L → ℝ) :=
    fun h _ ℓ ↦ mvstatProb L D h {ℓ}
  have ht : 0 ≤ t := by positivity
  have hO_ref_valid : IsValidMVStatOracle t L D O_ref := fun h 𝒮 ↦
    mvstatValid_self ht L D h 𝒮
  let O_adv (D' : PMF X) : (X → Fin L) → Finset (Finset (Fin L)) → (Fin L → ℝ) :=
    fun h _ ↦ if D' ∈ queryBadSet 𝒟₀ D κ h then fun ℓ ↦ mvstatProb L D' h {ℓ}
      else fun ℓ ↦ mvstatProb L D h {ℓ}
  have hO_adv_valid (D' : PMF X) (hD' : D' ∈ 𝒟₀) : IsValidMVStatOracle t L D' (O_adv D') := by
    intro h 𝒮
    dsimp only [O_adv]
    split_ifs with hbad
    · exact mvstatValid_self ht L D' h 𝒮
    · exact mvstatValid_ref_of_notMem_bad hL hκ hD' (hsupp0 D' hD') h hbad 𝒮
  have href_true_le : (∑ ω : Ω, if (A ω).run O_ref = true then (μ ω).toReal else 0) ≤ 1 / 3 := by
    have hsum1 : (∑ ω : Ω, if (A ω).run O_ref = true then (μ ω).toReal else 0) +
        (∑ ω : Ω, if (A ω).run O_ref = false then (μ ω).toReal else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun ω _ ↦ by cases (A ω).run O_ref <;> simp).trans
        (Cslib.Probability.PMF.sum_toReal μ)
    linarith [href O_ref hO_ref_valid]
  have havg_ge : (2 / 3 : ℝ) ≤
      (∑ D' ∈ 𝒟₀, ∑ ω : Ω, if (A ω).run (O_adv D') = true then (μ ω).toReal else 0) /
        (𝒟₀.card : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr h𝒟₀ne.card_pos)]
    calc (2 / 3 : ℝ) * (𝒟₀.card : ℝ)
        = ∑ _D' ∈ 𝒟₀, (2 / 3 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ D' ∈ 𝒟₀, ∑ ω : Ω, if (A ω).run (O_adv D') = true then (μ ω).toReal else 0 :=
          Finset.sum_le_sum fun D' hD' ↦ hplanted D' (h𝒟₀sub hD') (O_adv D') (hO_adv_valid D' hD')
  have hpt (D' : PMF X) (ω : Ω) :
      (if (A ω).run (O_adv D') = true then (μ ω).toReal else 0) ≤
        (if (A ω).run O_ref = true then (μ ω).toReal else 0) +
          (if D' ∈ (A ω).refBadSet 𝒟₀ D κ then (μ ω).toReal else 0) := by
    by_cases hbad : D' ∈ (A ω).refBadSet 𝒟₀ D κ
    · simp only [hbad, ↓reduceIte]
      have hnn : 0 ≤ (if (A ω).run O_ref = true then (μ ω).toReal else 0) := by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
      have hle : (if (A ω).run (O_adv D') = true then (μ ω).toReal else 0) ≤ (μ ω).toReal := by
        split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
      linarith
    · have heq := DetMVStatAlg.run_eq_ref_of_notMem_refBadSet 𝒟₀ D D' κ (A ω) hbad
      have hOeq : O_adv D' = (fun h _ ↦ if D' ∈ queryBadSet 𝒟₀ D κ h then
          fun ℓ ↦ mvstatProb L D' h {ℓ} else fun ℓ ↦ mvstatProb L D h {ℓ}) := rfl
      rw [hOeq, heq]
      simp only [hbad, ↓reduceIte, add_zero]
      exact le_rfl
  have hsum_le :
      (∑ D' ∈ 𝒟₀, ∑ ω : Ω, if (A ω).run (O_adv D') = true then (μ ω).toReal else 0) /
        (𝒟₀.card : ℝ) ≤
      (∑ ω : Ω, if (A ω).run O_ref = true then (μ ω).toReal else 0) +
        (q : ℝ) * (L : ℝ) / (d : ℝ) := by
    have hD0pos : (0 : ℝ) < (𝒟₀.card : ℝ) := Nat.cast_pos.mpr h𝒟₀ne.card_pos
    have hstep1 :
        (∑ D' ∈ 𝒟₀, ∑ ω : Ω, if (A ω).run (O_adv D') = true then (μ ω).toReal else 0) ≤
        (𝒟₀.card : ℝ) * (∑ ω : Ω, if (A ω).run O_ref = true then (μ ω).toReal else 0) +
          ∑ ω : Ω, (μ ω).toReal * (((A ω).refBadSet 𝒟₀ D κ).card : ℝ) := by
      calc (∑ D' ∈ 𝒟₀, ∑ ω : Ω, if (A ω).run (O_adv D') = true then (μ ω).toReal else 0)
          ≤ ∑ D' ∈ 𝒟₀, ∑ ω : Ω,
              ((if (A ω).run O_ref = true then (μ ω).toReal else 0) +
                (if D' ∈ (A ω).refBadSet 𝒟₀ D κ then (μ ω).toReal else 0)) :=
            Finset.sum_le_sum fun D' _ ↦ Finset.sum_le_sum fun ω _ ↦ hpt D' ω
        _ = (∑ _D' ∈ 𝒟₀, ∑ ω : Ω, if (A ω).run O_ref = true then (μ ω).toReal else 0) +
              ∑ D' ∈ 𝒟₀, ∑ ω : Ω, if D' ∈ (A ω).refBadSet 𝒟₀ D κ then (μ ω).toReal else 0 := by
            simp_rw [Finset.sum_add_distrib]
        _ = (𝒟₀.card : ℝ) * (∑ ω : Ω, if (A ω).run O_ref = true then (μ ω).toReal else 0) +
              ∑ ω : Ω, ∑ D' ∈ 𝒟₀, if D' ∈ (A ω).refBadSet 𝒟₀ D κ then (μ ω).toReal else 0 := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
        _ ≤ (𝒟₀.card : ℝ) * (∑ ω : Ω, if (A ω).run O_ref = true then (μ ω).toReal else 0) +
              ∑ ω : Ω, (μ ω).toReal * (((A ω).refBadSet 𝒟₀ D κ).card : ℝ) := by
            refine add_le_add le_rfl (Finset.sum_le_sum fun ω _ ↦ ?_)
            rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_comm]
            exact mul_le_mul_of_nonneg_left
              (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right)
              ENNReal.toReal_nonneg
    have hstep2 : ∑ ω : Ω, (μ ω).toReal * (((A ω).refBadSet 𝒟₀ D κ).card : ℝ) ≤
        (q : ℝ) * (L : ℝ) * ((𝒟₀.card : ℝ) / (d : ℝ)) := by
      calc ∑ ω : Ω, (μ ω).toReal * (((A ω).refBadSet 𝒟₀ D κ).card : ℝ)
          ≤ ∑ ω : Ω, (μ ω).toReal * ((q : ℝ) * (L : ℝ) * ((𝒟₀.card : ℝ) / (d : ℝ))) :=
            Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
              (DetMVStatAlg.card_refBadSet_le hd1 h𝒟₀ne hsupp0 h𝒟₀bound (A ω))
              ENNReal.toReal_nonneg
        _ = (∑ ω : Ω, (μ ω).toReal) * ((q : ℝ) * (L : ℝ) * ((𝒟₀.card : ℝ) / (d : ℝ))) := by
            rw [← Finset.sum_mul]
        _ = (q : ℝ) * (L : ℝ) * ((𝒟₀.card : ℝ) / (d : ℝ)) := by
            rw [Cslib.Probability.PMF.sum_toReal μ, one_mul]
    rw [div_le_iff₀ hD0pos]
    have hmul : ((∑ ω : Ω, if (A ω).run O_ref = true then (μ ω).toReal else 0) +
          (q : ℝ) * (L : ℝ) / (d : ℝ)) * (𝒟₀.card : ℝ) =
        (𝒟₀.card : ℝ) * (∑ ω : Ω, if (A ω).run O_ref = true then (μ ω).toReal else 0) +
          (q : ℝ) * (L : ℝ) * ((𝒟₀.card : ℝ) / (d : ℝ)) := by ring
    linarith
  have h13 : (1 / 3 : ℝ) ≤ (q : ℝ) * (L : ℝ) / (d : ℝ) := by linarith
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (L : ℝ))]
  rw [le_div_iff₀ hdpos] at h13; linarith

/-! ### `1-MSTAT` query lower bound from statistical dimension -/

/-- Leaf output of a deterministic `1-MSTAT(L)` tree along transcript `y : Fin m → Fin L`. -/
private def DetOneMStatAlg.eval {X : Type*} {L : ℕ} :
    ∀ {m : ℕ}, DetOneMStatAlg X L m → (Fin m → Fin L) → Bool
  | 0, .decide b, _ => b
  | _ + 1, .query _ next, y => (next (y 0)).eval (fun i ↦ y i.succ)

/-- Probability of transcript `y : Fin m → Fin L` under a query-response kernel `K`. -/
private def DetOneMStatAlg.transcriptProb {X : Type*} {L : ℕ}
    (K : (X → Fin L) → Fin L → ℝ) :
    ∀ {m : ℕ}, DetOneMStatAlg X L m → (Fin m → Fin L) → ℝ
  | 0, .decide _, _ => 1
  | _ + 1, .query h next, y => K h (y 0) * (next (y 0)).transcriptProb K (fun i ↦ y i.succ)

/-- Boolean indicator stating that along transcript `y`, the algorithm visits some query `h` for
which `D' ∈ queryBadSet 𝒟₀ D κ h`. -/
private noncomputable def DetOneMStatAlg.hitsBad {X : Type*} [Fintype X] [DecidableEq (PMF X)]
    {L : ℕ} (𝒟₀ : Finset (PMF X)) (D D' : PMF X) (κ : ℝ) :
    ∀ {m : ℕ}, DetOneMStatAlg X L m → (Fin m → Fin L) → Bool
  | 0, .decide _, _ => false
  | _ + 1, .query h next, y =>
    Decidable.decide (D' ∈ queryBadSet 𝒟₀ D κ h) ||
      (next (y 0)).hitsBad 𝒟₀ D D' κ (fun i ↦ y i.succ)

private theorem DetOneMStatAlg.transcriptProb_nonneg {X : Type*} {L : ℕ}
    {K : (X → Fin L) → Fin L → ℝ} (hK : ∀ h ℓ, 0 ≤ K h ℓ) :
    ∀ {m : ℕ} (alg : DetOneMStatAlg X L m) (y : Fin m → Fin L),
      0 ≤ alg.transcriptProb K y
  | 0, .decide _, _ => zero_le_one
  | _ + 1, .query h next, y =>
    mul_nonneg (hK h (y 0)) (DetOneMStatAlg.transcriptProb_nonneg hK (next (y 0)) _)

private theorem DetOneMStatAlg.sum_transcriptProb {X : Type*} {L : ℕ}
    {K : (X → Fin L) → Fin L → ℝ} (hKsum : ∀ h, ∑ ℓ : Fin L, K h ℓ = 1) :
    ∀ {m : ℕ} (alg : DetOneMStatAlg X L m),
      ∑ y : Fin m → Fin L, alg.transcriptProb K y = 1
  | 0, .decide _ => by simp [DetOneMStatAlg.transcriptProb]
  | m + 1, .query h next => by
    simp only [DetOneMStatAlg.transcriptProb]
    rw [Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) ↦ Fin L)).symm
      (fun x ↦ K h (x 0) * (next (x 0)).transcriptProb K (fun i ↦ x i.succ))
      (fun p ↦ K h p.1 * (next p.1).transcriptProb K p.2) (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    have hinner (ℓ : Fin L) :
        ∑ z : Fin m → Fin L, K h ℓ * (next ℓ).transcriptProb K z = K h ℓ := by
      rw [← Finset.mul_sum, DetOneMStatAlg.sum_transcriptProb hKsum (next ℓ), mul_one]
    simp_rw [hinner]
    exact hKsum h

private theorem DetOneMStatAlg.acceptProb_eq_sum_transcriptProb {X : Type*} [Fintype X] {L : ℕ}
    (D : PMF X) :
    ∀ {m : ℕ} (alg : DetOneMStatAlg X L m),
      alg.acceptProb D =
        ∑ y : Fin m → Fin L,
          if alg.eval y = true then alg.transcriptProb (fun h ℓ ↦ mvstatProb L D h {ℓ}) y else 0
  | 0, .decide b => by
    cases b <;> simp [DetOneMStatAlg.acceptProb, DetOneMStatAlg.eval, DetOneMStatAlg.transcriptProb]
  | m + 1, .query h next => by
    simp only [DetOneMStatAlg.acceptProb, DetOneMStatAlg.eval, DetOneMStatAlg.transcriptProb]
    rw [Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) ↦ Fin L)).symm
      (fun x ↦ if (next (x 0)).eval (fun i ↦ x i.succ) = true then
        mvstatProb L D h {x 0} *
          (next (x 0)).transcriptProb (fun h ℓ ↦ mvstatProb L D h {ℓ}) (fun i ↦ x i.succ)
      else 0)
      (fun p ↦ if (next p.1).eval p.2 = true then
        mvstatProb L D h {p.1} * (next p.1).transcriptProb (fun h ℓ ↦ mvstatProb L D h {ℓ}) p.2
      else 0) (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [DetOneMStatAlg.acceptProb_eq_sum_transcriptProb D (next ℓ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    split_ifs <;> simp

/-- Multiplicative Bhattacharyya lower bound on adaptive `m`-step trees. -/
private theorem DetOneMStatAlg.bhattacharyya_ge {X : Type*} {L : ℕ}
    {K₁ K₂ : (X → Fin L) → Fin L → ℝ}
    (hK₁ : ∀ h ℓ, 0 ≤ K₁ h ℓ) (hK₂ : ∀ h ℓ, 0 ≤ K₂ h ℓ)
    {c : ℝ} (hc0 : 0 ≤ c) (hstep : ∀ h, c ≤ ∑ ℓ : Fin L, Real.sqrt (K₁ h ℓ * K₂ h ℓ)) :
    ∀ {m : ℕ} (alg : DetOneMStatAlg X L m),
      c ^ m ≤ ∑ y : Fin m → Fin L,
        Real.sqrt (alg.transcriptProb K₁ y * alg.transcriptProb K₂ y)
  | 0, .decide _ => by simp [DetOneMStatAlg.transcriptProb]
  | m + 1, .query h next => by
    simp only [DetOneMStatAlg.transcriptProb]
    rw [Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) ↦ Fin L)).symm
      (fun x ↦ Real.sqrt (K₁ h (x 0) * (next (x 0)).transcriptProb K₁ (fun i ↦ x i.succ) *
        (K₂ h (x 0) * (next (x 0)).transcriptProb K₂ (fun i ↦ x i.succ))))
      (fun p ↦ Real.sqrt (K₁ h p.1 * (next p.1).transcriptProb K₁ p.2 *
        (K₂ h p.1 * (next p.1).transcriptProb K₂ p.2))) (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    have hfac (ℓ : Fin L) (z : Fin m → Fin L) :
        Real.sqrt (K₁ h ℓ * (next ℓ).transcriptProb K₁ z *
          (K₂ h ℓ * (next ℓ).transcriptProb K₂ z)) =
        Real.sqrt (K₁ h ℓ * K₂ h ℓ) *
          Real.sqrt ((next ℓ).transcriptProb K₁ z * (next ℓ).transcriptProb K₂ z) := by
      rw [show K₁ h ℓ * (next ℓ).transcriptProb K₁ z *
            (K₂ h ℓ * (next ℓ).transcriptProb K₂ z) =
          (K₁ h ℓ * K₂ h ℓ) *
            ((next ℓ).transcriptProb K₁ z * (next ℓ).transcriptProb K₂ z) by ring]
      exact Real.sqrt_mul (mul_nonneg (hK₁ h ℓ) (hK₂ h ℓ)) _
    simp_rw [hfac, ← Finset.mul_sum]
    calc c ^ (m + 1)
        = c * c ^ m := by rw [pow_succ']
      _ ≤ (∑ ℓ : Fin L, Real.sqrt (K₁ h ℓ * K₂ h ℓ)) * c ^ m :=
          mul_le_mul_of_nonneg_right (hstep h) (pow_nonneg hc0 m)
      _ = ∑ ℓ : Fin L, Real.sqrt (K₁ h ℓ * K₂ h ℓ) * c ^ m := Finset.sum_mul _ _ _
      _ ≤ ∑ ℓ : Fin L, Real.sqrt (K₁ h ℓ * K₂ h ℓ) *
            ∑ z : Fin m → Fin L,
              Real.sqrt ((next ℓ).transcriptProb K₁ z * (next ℓ).transcriptProb K₂ z) :=
          Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left
            (DetOneMStatAlg.bhattacharyya_ge hK₁ hK₂ hc0 hstep (next ℓ)) (Real.sqrt_nonneg _)

/-- Hellinger-to-TV bound on any finite type: for two probability vectors `P, Q : α → ℝ` and any
event `E : α → Prop`, $|\Pr_P[E] - \Pr_Q[E]| \le \sqrt{2(1 - \sum_y \sqrt{P(y) Q(y)})}$. -/
private theorem abs_event_sub_le_sqrt_hellinger {α : Type*} [Fintype α]
    {P Q : α → ℝ} (hP0 : ∀ y, 0 ≤ P y) (hQ0 : ∀ y, 0 ≤ Q y)
    (hP1 : ∑ y : α, P y = 1) (hQ1 : ∑ y : α, Q y = 1)
    (E : α → Prop) [DecidablePred E] :
    |(∑ y : α, if E y then P y else 0) - (∑ y : α, if E y then Q y else 0)| ≤
      Real.sqrt (2 * (1 - ∑ y : α, Real.sqrt (P y * Q y))) := by
  have hL1 : ∑ y : α, |P y - Q y| ≤ 2 * Real.sqrt (2 * (1 - ∑ y : α, Real.sqrt (P y * Q y))) := by
    have hfactor (y : α) :
        |P y - Q y| =
          |Real.sqrt (P y) - Real.sqrt (Q y)| * (Real.sqrt (P y) + Real.sqrt (Q y)) := by
      have hdiff : P y - Q y =
          (Real.sqrt (P y) - Real.sqrt (Q y)) * (Real.sqrt (P y) + Real.sqrt (Q y)) := by
        nlinarith [Real.sq_sqrt (hP0 y), Real.sq_sqrt (hQ0 y)]
      rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
      (fun y ↦ |Real.sqrt (P y) - Real.sqrt (Q y)|)
      (fun y ↦ Real.sqrt (P y) + Real.sqrt (Q y))
    have hS1 : ∑ y : α, |Real.sqrt (P y) - Real.sqrt (Q y)| ^ 2 =
        2 * (1 - ∑ y : α, Real.sqrt (P y * Q y)) := by
      have ht (y : α) : |Real.sqrt (P y) - Real.sqrt (Q y)| ^ 2 =
          P y + Q y - 2 * Real.sqrt (P y * Q y) := by
        rw [sq_abs, sub_sq, Real.sq_sqrt (hP0 y), Real.sq_sqrt (hQ0 y), Real.sqrt_mul (hP0 y)]; ring
      simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hP1, hQ1]; ring
    have hS2 : ∑ y : α, (Real.sqrt (P y) + Real.sqrt (Q y)) ^ 2 =
        2 * (1 + ∑ y : α, Real.sqrt (P y * Q y)) := by
      have ht (y : α) : (Real.sqrt (P y) + Real.sqrt (Q y)) ^ 2 =
          P y + Q y + 2 * Real.sqrt (P y * Q y) := by
        rw [add_sq, Real.sq_sqrt (hP0 y), Real.sq_sqrt (hQ0 y), Real.sqrt_mul (hP0 y)]; ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, hP1, hQ1]; ring
    have hBC_le1 : ∑ y : α, Real.sqrt (P y * Q y) ≤ 1 := by
      have hnn : 0 ≤ ∑ y : α, |Real.sqrt (P y) - Real.sqrt (Q y)| ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith [hS1]
    have hL1_sq : (∑ y : α, |P y - Q y|) ^ 2 ≤
        4 * (2 * (1 - ∑ y : α, Real.sqrt (P y * Q y))) := by
      simp_rw [hfactor]
      rw [hS1, hS2] at hcs
      have hS2_le : 2 * (1 + ∑ y : α, Real.sqrt (P y * Q y)) ≤ 4 := by linarith
      have hS1_nn : 0 ≤ 2 * (1 - ∑ y : α, Real.sqrt (P y * Q y)) := by linarith
      nlinarith
    have hnn : 0 ≤ ∑ y : α, |P y - Q y| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h4 : Real.sqrt (4 * (2 * (1 - ∑ y : α, Real.sqrt (P y * Q y)))) =
        2 * Real.sqrt (2 * (1 - ∑ y : α, Real.sqrt (P y * Q y))) := by
      have hsq4 : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [Real.sqrt_mul (by norm_num), hsq4]
    rw [← h4]
    exact (Real.sqrt_sq hnn).symm.trans_le (Real.sqrt_le_sqrt hL1_sq)
  have hhalf : |(∑ y : α, if E y then P y else 0) - (∑ y : α, if E y then Q y else 0)| ≤
      (∑ y : α, |P y - Q y|) / 2 := by
    have hsum0 : (∑ y : α, if E y then P y - Q y else 0) +
        (∑ y : α, if ¬E y then P y - Q y else 0) = 0 := by
      rw [← Finset.sum_add_distrib]
      have hterm (y : α) : (if E y then P y - Q y else 0) + (if ¬E y then P y - Q y else 0) =
          P y - Q y := by by_cases hy : E y <;> simp [hy]
      simp_rw [hterm, Finset.sum_sub_distrib, hP1, hQ1, sub_self]
    have heq1 : (∑ y : α, if E y then P y else 0) - (∑ y : α, if E y then Q y else 0) =
        ∑ y : α, if E y then P y - Q y else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
    have heq2 : |(∑ y : α, if E y then P y - Q y else 0)| =
        |(∑ y : α, if ¬E y then P y - Q y else 0)| := by
      have : (∑ y : α, if E y then P y - Q y else 0) =
          -(∑ y : α, if ¬E y then P y - Q y else 0) := by linarith
      rw [this, abs_neg]
    have hle1 : |∑ y : α, if E y then P y - Q y else 0| ≤
        ∑ y : α, if E y then |P y - Q y| else 0 :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp)
    have hle2 : |∑ y : α, if ¬E y then P y - Q y else 0| ≤
        ∑ y : α, if ¬E y then |P y - Q y| else 0 :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp)
    have hsum_abs : (∑ y : α, if E y then |P y - Q y| else 0) +
        (∑ y : α, if ¬E y then |P y - Q y| else 0) = ∑ y : α, |P y - Q y| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ by by_cases hy : E y <;> simp [hy]
    rw [heq1]
    linarith
  linarith

/-- Single-step Bhattacharyya lower bound for the truncated kernel:
$\sum_\ell \sqrt{\tilde{p}_\ell p_\ell} \ge 1 - \frac{1}{2} L \kappa^2$. -/
private theorem single_step_bhattacharyya_ge {X : Type*} [Fintype X] [DecidableEq (PMF X)] {L : ℕ}
    {𝒟₀ : Finset (PMF X)} {D D' : PMF X} {κ : ℝ}
    (hD' : D' ∈ 𝒟₀) (hsupp : D'.support ⊆ D.support) (h : X → Fin L) :
    1 - (1 / 2 : ℝ) * (L : ℝ) * κ ^ 2 ≤
      ∑ ℓ : Fin L, Real.sqrt
        ((if D' ∈ queryBadSet 𝒟₀ D κ h then mvstatProb L D h {ℓ} else mvstatProb L D' h {ℓ}) *
          mvstatProb L D h {ℓ}) := by
  by_cases hbad : D' ∈ queryBadSet 𝒟₀ D κ h
  · simp only [hbad, ↓reduceIte]
    have hterm (ℓ : Fin L) :
        Real.sqrt (mvstatProb L D h {ℓ} * mvstatProb L D h {ℓ}) = mvstatProb L D h {ℓ} :=
      Real.sqrt_mul_self (mvstatProb_nonneg L D h {ℓ})
    simp_rw [hterm, sum_mvstatProb_singleton]
    have : 0 ≤ (1 / 2 : ℝ) * (L : ℝ) * κ ^ 2 := by positivity
    linarith
  · simp only [hbad, ↓reduceIte]
    have hhell (ℓ : Fin L) :
        (Real.sqrt (mvstatProb L D' h {ℓ}) - Real.sqrt (mvstatProb L D h {ℓ})) ^ 2 ≤ κ ^ 2 := by
      set a := mvstatProb L D' h {ℓ}
      set b := mvstatProb L D h {ℓ}
      have ha : 0 ≤ a := mvstatProb_nonneg L D' h {ℓ}
      have hb : 0 ≤ b := mvstatProb_nonneg L D h {ℓ}
      by_cases hb0 : b = 0
      · have ha0 : a = 0 := mvstatProb_eq_zero_of_support hsupp h {ℓ} hb0
        simp [ha0, hb0, sq_nonneg]
      · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        have hdiff := abs_mvstatProb_sub_le_of_notMem_bad hD' hsupp h hbad ℓ
        have hdiff_sq : (a - b) ^ 2 ≤ κ ^ 2 * b := by
          have := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
          rwa [sq_abs, mul_pow, Real.sq_sqrt hb] at this
        have hprod : b * (Real.sqrt a - Real.sqrt b) ^ 2 ≤ (a - b) ^ 2 := by
          have hsq_eq : (Real.sqrt a - Real.sqrt b) ^ 2 * (Real.sqrt a + Real.sqrt b) ^ 2 =
              (a - b) ^ 2 := by
            have h1 : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
              nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
            rw [← mul_pow, h1]
          have hge : b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
            nlinarith [Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]
          calc b * (Real.sqrt a - Real.sqrt b) ^ 2
              = (Real.sqrt a - Real.sqrt b) ^ 2 * b := by ring
            _ ≤ (Real.sqrt a - Real.sqrt b) ^ 2 * (Real.sqrt a + Real.sqrt b) ^ 2 :=
                mul_le_mul_of_nonneg_left hge (sq_nonneg _)
            _ = (a - b) ^ 2 := hsq_eq
        nlinarith
    have hsum : ∑ ℓ : Fin L,
        (Real.sqrt (mvstatProb L D' h {ℓ}) - Real.sqrt (mvstatProb L D h {ℓ})) ^ 2 ≤
        (L : ℝ) * κ ^ 2 := by
      calc ∑ ℓ : Fin L,
            (Real.sqrt (mvstatProb L D' h {ℓ}) - Real.sqrt (mvstatProb L D h {ℓ})) ^ 2
          ≤ ∑ _ℓ : Fin L, κ ^ 2 := Finset.sum_le_sum fun ℓ _ ↦ hhell ℓ
        _ = (L : ℝ) * κ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hexp : ∑ ℓ : Fin L,
        (Real.sqrt (mvstatProb L D' h {ℓ}) - Real.sqrt (mvstatProb L D h {ℓ})) ^ 2 =
        2 - 2 * ∑ ℓ : Fin L, Real.sqrt (mvstatProb L D' h {ℓ} * mvstatProb L D h {ℓ}) := by
      have hterm (ℓ : Fin L) :
          (Real.sqrt (mvstatProb L D' h {ℓ}) - Real.sqrt (mvstatProb L D h {ℓ})) ^ 2 =
            mvstatProb L D' h {ℓ} + mvstatProb L D h {ℓ} -
              2 * Real.sqrt (mvstatProb L D' h {ℓ} * mvstatProb L D h {ℓ}) := by
        rw [sub_sq, Real.sq_sqrt (mvstatProb_nonneg L D' h {ℓ}),
          Real.sq_sqrt (mvstatProb_nonneg L D h {ℓ}),
          Real.sqrt_mul (mvstatProb_nonneg L D' h {ℓ})]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_mvstatProb_singleton]
      ring
    linarith

/-- On transcripts not hitting any bad node, the true `D'`-kernel and truncated kernel assign the
exact same probability. -/
private theorem DetOneMStatAlg.transcriptProb_eq_of_not_hitsBad {X : Type*} [Fintype X]
    [DecidableEq (PMF X)] {L : ℕ} (𝒟₀ : Finset (PMF X)) (D D' : PMF X) (κ : ℝ) :
    ∀ {m : ℕ} (alg : DetOneMStatAlg X L m) (y : Fin m → Fin L),
      alg.hitsBad 𝒟₀ D D' κ y ≠ true →
      alg.transcriptProb (fun h ℓ ↦ mvstatProb L D' h {ℓ}) y =
        alg.transcriptProb (fun h ℓ ↦
          if D' ∈ queryBadSet 𝒟₀ D κ h then mvstatProb L D h {ℓ} else mvstatProb L D' h {ℓ}) y
  | 0, .decide _, _, _ => rfl
  | _ + 1, .query h next, y, hnot => by
    simp only [DetOneMStatAlg.hitsBad, ne_eq, Bool.or_eq_true, decide_eq_true_eq, not_or] at hnot
    simp only [DetOneMStatAlg.transcriptProb, hnot.1, ↓reduceIte]
    rw [DetOneMStatAlg.transcriptProb_eq_of_not_hitsBad 𝒟₀ D D' κ (next (y 0)) _ hnot.2]

/-- Average over $D' \in \mathcal{D}_0$ of the probability under $D$ that an $m$-step tree hits a
bad query is at most $m L / d$. -/
private theorem DetOneMStatAlg.avg_hitsBad_prob_le {X : Type*} [Fintype X] [DecidableEq (PMF X)]
    {L : ℕ} {𝒟₀ : Finset (PMF X)} {D : PMF X} {κ : ℝ} {d : ℕ}
    (hd1 : 1 ≤ d) (h𝒟₀ne : 𝒟₀.Nonempty)
    (hsupp : ∀ D' ∈ 𝒟₀, D'.support ⊆ D.support)
    (hsd : ∀ 𝒟' : Finset (PMF X), 𝒟' ⊆ 𝒟₀ → 𝒟'.Nonempty →
      (𝒟₀.card : ℝ) / (d : ℝ) ≤ (𝒟'.card : ℝ) → discNorm 𝒟' D ≤ κ) :
    ∀ {m : ℕ} (alg : DetOneMStatAlg X L m),
      (∑ D' ∈ 𝒟₀, ∑ y : Fin m → Fin L,
        if alg.hitsBad 𝒟₀ D D' κ y = true then
          alg.transcriptProb (fun h ℓ ↦ mvstatProb L D h {ℓ}) y
        else 0) / (𝒟₀.card : ℝ) ≤ (m : ℝ) * (L : ℝ) / (d : ℝ)
  | 0, .decide _ => by
    simp [DetOneMStatAlg.hitsBad]
  | m + 1, .query h next => by
    have hD0pos : (0 : ℝ) < (𝒟₀.card : ℝ) := Nat.cast_pos.mpr h𝒟₀ne.card_pos
    have hstep (D' : PMF X) :
        (∑ y : Fin (m + 1) → Fin L,
          if (DetOneMStatAlg.query h next).hitsBad 𝒟₀ D D' κ y = true then
            (DetOneMStatAlg.query h next).transcriptProb (fun h ℓ ↦ mvstatProb L D h {ℓ}) y
          else 0) ≤
        (if D' ∈ queryBadSet 𝒟₀ D κ h then (1 : ℝ) else 0) +
          ∑ ℓ : Fin L, mvstatProb L D h {ℓ} *
            ∑ z : Fin m → Fin L,
              if (next ℓ).hitsBad 𝒟₀ D D' κ z = true then
                (next ℓ).transcriptProb (fun h ℓ ↦ mvstatProb L D h {ℓ}) z
              else 0 := by
      simp only [DetOneMStatAlg.hitsBad, Bool.or_eq_true, decide_eq_true_eq,
        DetOneMStatAlg.transcriptProb]
      rw [Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) ↦ Fin L)).symm
        (fun x ↦ if D' ∈ queryBadSet 𝒟₀ D κ h ∨
            (next (x 0)).hitsBad 𝒟₀ D D' κ (fun i ↦ x i.succ) = true then
          mvstatProb L D h {x 0} *
            (next (x 0)).transcriptProb (fun h ℓ ↦ mvstatProb L D h {ℓ}) (fun i ↦ x i.succ)
        else 0)
        (fun p ↦ if D' ∈ queryBadSet 𝒟₀ D κ h ∨ (next p.1).hitsBad 𝒟₀ D D' κ p.2 = true then
          mvstatProb L D h {p.1} *
            (next p.1).transcriptProb (fun h ℓ ↦ mvstatProb L D h {ℓ}) p.2
        else 0) (fun _ ↦ rfl)]
      rw [Fintype.sum_prod_type]
      by_cases hbad : D' ∈ queryBadSet 𝒟₀ D κ h
      · simp only [hbad, true_or, ↓reduceIte]
        have hsum1 : ∑ ℓ : Fin L, ∑ z : Fin m → Fin L,
            mvstatProb L D h {ℓ} *
              (next ℓ).transcriptProb (fun h ℓ ↦ mvstatProb L D h {ℓ}) z = 1 := by
          have hinner (ℓ : Fin L) :
              ∑ z : Fin m → Fin L,
                mvstatProb L D h {ℓ} *
                  (next ℓ).transcriptProb (fun h ℓ ↦ mvstatProb L D h {ℓ}) z =
                mvstatProb L D h {ℓ} := by
            rw [← Finset.mul_sum,
              DetOneMStatAlg.sum_transcriptProb (fun h' ↦ sum_mvstatProb_singleton L D h')
                (next ℓ), mul_one]
          simp_rw [hinner, sum_mvstatProb_singleton]
        rw [hsum1]
        have hnn : 0 ≤ ∑ ℓ : Fin L, mvstatProb L D h {ℓ} *
            ∑ z : Fin m → Fin L,
              if (next ℓ).hitsBad 𝒟₀ D D' κ z = true then
                (next ℓ).transcriptProb (fun h ℓ ↦ mvstatProb L D h {ℓ}) z
              else 0 :=
          Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (mvstatProb_nonneg L D h {ℓ}) <|
            Finset.sum_nonneg fun z _ ↦ by
              split_ifs
              · exact DetOneMStatAlg.transcriptProb_nonneg
                  (fun h' ℓ' ↦ mvstatProb_nonneg L D h' {ℓ'}) (next ℓ) z
              · exact le_rfl
        linarith
      · simp only [hbad, false_or, ↓reduceIte, zero_add]
        refine le_of_eq (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        split_ifs <;> simp
    have hbad_avg :
        (∑ D' ∈ 𝒟₀, if D' ∈ queryBadSet 𝒟₀ D κ h then (1 : ℝ) else 0) / (𝒟₀.card : ℝ) ≤
          (L : ℝ) / (d : ℝ) := by
      rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one, div_le_iff₀ hD0pos]
      have hcard_le : ((𝒟₀ ∩ queryBadSet 𝒟₀ D κ h).card : ℝ) ≤
          ((queryBadSet 𝒟₀ D κ h).card : ℝ) := by
        exact_mod_cast Finset.card_le_card Finset.inter_subset_right
      have hqb := card_queryBadSet_le hd1 h𝒟₀ne hsupp hsd h
      have hmul : (L : ℝ) / (d : ℝ) * (𝒟₀.card : ℝ) = (L : ℝ) * ((𝒟₀.card : ℝ) / (d : ℝ)) := by
        ring
      linarith
    have hih_avg :
        (∑ D' ∈ 𝒟₀, ∑ ℓ : Fin L, mvstatProb L D h {ℓ} *
          ∑ z : Fin m → Fin L,
            if (next ℓ).hitsBad 𝒟₀ D D' κ z = true then
              (next ℓ).transcriptProb (fun h ℓ ↦ mvstatProb L D h {ℓ}) z
            else 0) / (𝒟₀.card : ℝ) ≤ (m : ℝ) * (L : ℝ) / (d : ℝ) := by
      rw [Finset.sum_comm, Finset.sum_div]
      calc ∑ ℓ : Fin L, (∑ D' ∈ 𝒟₀, mvstatProb L D h {ℓ} *
              ∑ z : Fin m → Fin L,
                if (next ℓ).hitsBad 𝒟₀ D D' κ z = true then
                  (next ℓ).transcriptProb (fun h ℓ ↦ mvstatProb L D h {ℓ}) z
                else 0) / (𝒟₀.card : ℝ)
          = ∑ ℓ : Fin L, mvstatProb L D h {ℓ} *
              ((∑ D' ∈ 𝒟₀, ∑ z : Fin m → Fin L,
                if (next ℓ).hitsBad 𝒟₀ D D' κ z = true then
                  (next ℓ).transcriptProb (fun h ℓ ↦ mvstatProb L D h {ℓ}) z
                else 0) / (𝒟₀.card : ℝ)) := by
            refine Finset.sum_congr rfl fun ℓ _ ↦ by rw [← Finset.mul_sum, mul_div_assoc]
        _ ≤ ∑ ℓ : Fin L, mvstatProb L D h {ℓ} * ((m : ℝ) * (L : ℝ) / (d : ℝ)) :=
            Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left
              (DetOneMStatAlg.avg_hitsBad_prob_le hd1 h𝒟₀ne hsupp hsd (next ℓ))
              (mvstatProb_nonneg L D h {ℓ})
        _ = (m : ℝ) * (L : ℝ) / (d : ℝ) := by
            rw [← Finset.sum_mul, sum_mvstatProb_singleton, one_mul]
    calc (∑ D' ∈ 𝒟₀, ∑ y : Fin (m + 1) → Fin L,
            if (DetOneMStatAlg.query h next).hitsBad 𝒟₀ D D' κ y = true then
              (DetOneMStatAlg.query h next).transcriptProb (fun h ℓ ↦ mvstatProb L D h {ℓ}) y
            else 0) / (𝒟₀.card : ℝ)
        ≤ (∑ D' ∈ 𝒟₀, ((if D' ∈ queryBadSet 𝒟₀ D κ h then (1 : ℝ) else 0) +
            ∑ ℓ : Fin L, mvstatProb L D h {ℓ} *
              ∑ z : Fin m → Fin L,
                if (next ℓ).hitsBad 𝒟₀ D D' κ z = true then
                  (next ℓ).transcriptProb (fun h ℓ ↦ mvstatProb L D h {ℓ}) z
                else 0)) / (𝒟₀.card : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun D' _ ↦ hstep D') hD0pos.le
      _ = (∑ D' ∈ 𝒟₀, if D' ∈ queryBadSet 𝒟₀ D κ h then (1 : ℝ) else 0) / (𝒟₀.card : ℝ) +
            (∑ D' ∈ 𝒟₀, ∑ ℓ : Fin L, mvstatProb L D h {ℓ} *
              ∑ z : Fin m → Fin L,
                if (next ℓ).hitsBad 𝒟₀ D D' κ z = true then
                  (next ℓ).transcriptProb (fun h ℓ ↦ mvstatProb L D h {ℓ}) z
                else 0) / (𝒟₀.card : ℝ) := by
          rw [Finset.sum_add_distrib, add_div]
      _ ≤ (L : ℝ) / (d : ℝ) + (m : ℝ) * (L : ℝ) / (d : ℝ) := add_le_add hbad_avg hih_avg
      _ = ((m + 1 : ℕ) : ℝ) * (L : ℝ) / (d : ℝ) := by push_cast; ring

/-- Per-tree average distinguishing advantage bound for `1-MSTAT(L)`:
$$\frac{1}{|\mathcal{D}_0|} \sum_{D' \in \mathcal{D}_0}
  \bigl|\mathrm{acceptProb}_{D'}(\mathrm{alg}) - \mathrm{acceptProb}_D(\mathrm{alg})\bigr|
  \le \frac{m L}{d} + 2\sqrt{m L \kappa^2}.$$ -/
private theorem DetOneMStatAlg.avg_acceptProb_sub_le {X : Type*} [Fintype X] {L m : ℕ}
    {𝒟₀ : Finset (PMF X)} {D : PMF X} {κ : ℝ} {d : ℕ}
    (hd1 : 1 ≤ d) (h𝒟₀ne : 𝒟₀.Nonempty)
    (hsupp : ∀ D' ∈ 𝒟₀, D'.support ⊆ D.support)
    (hsd : ∀ 𝒟' : Finset (PMF X), 𝒟' ⊆ 𝒟₀ → 𝒟'.Nonempty →
      (𝒟₀.card : ℝ) / (d : ℝ) ≤ (𝒟'.card : ℝ) → discNorm 𝒟' D ≤ κ)
    (alg : DetOneMStatAlg X L m) :
    (∑ D' ∈ 𝒟₀, |alg.acceptProb D' - alg.acceptProb D|) / (𝒟₀.card : ℝ) ≤
      (m : ℝ) * (L : ℝ) / (d : ℝ) + 2 * Real.sqrt ((m : ℝ) * (L : ℝ) * κ ^ 2) := by
  classical
  have hD0pos : (0 : ℝ) < (𝒟₀.card : ℝ) := Nat.cast_pos.mpr h𝒟₀ne.card_pos
  have hacc_bounds (P : PMF X) : 0 ≤ alg.acceptProb P ∧ alg.acceptProb P ≤ 1 := by
    rw [DetOneMStatAlg.acceptProb_eq_sum_transcriptProb]
    constructor
    · refine Finset.sum_nonneg fun y _ ↦ ?_
      split_ifs
      · exact DetOneMStatAlg.transcriptProb_nonneg
          (fun h' ℓ' ↦ mvstatProb_nonneg L P h' {ℓ'}) alg y
      · exact le_rfl
    · calc ∑ y : Fin m → Fin L,
            (if alg.eval y = true then
              alg.transcriptProb (fun h ℓ ↦ mvstatProb L P h {ℓ}) y else 0)
          ≤ ∑ y : Fin m → Fin L, alg.transcriptProb (fun h ℓ ↦ mvstatProb L P h {ℓ}) y :=
            Finset.sum_le_sum fun y _ ↦ by
              split_ifs
              · exact le_rfl
              · exact DetOneMStatAlg.transcriptProb_nonneg
                  (fun h' ℓ' ↦ mvstatProb_nonneg L P h' {ℓ'}) alg y
        _ = 1 := DetOneMStatAlg.sum_transcriptProb (fun h' ↦ sum_mvstatProb_singleton L P h') alg
  by_cases hm0 : m = 0
  · subst hm0; cases alg; simp [DetOneMStatAlg.acceptProb]
  by_cases hsmall : (1 / 2 : ℝ) * (L : ℝ) * κ ^ 2 ≤ 1
  · have hD'_bound (D' : PMF X) (hD' : D' ∈ 𝒟₀) :
        |alg.acceptProb D' - alg.acceptProb D| ≤
          (∑ y : Fin m → Fin L,
            if alg.hitsBad 𝒟₀ D D' κ y = true then
              alg.transcriptProb (fun h ℓ ↦ mvstatProb L D h {ℓ}) y
            else 0) +
          2 * Real.sqrt ((m : ℝ) * (L : ℝ) * κ ^ 2) := by
      let K_D : (X → Fin L) → Fin L → ℝ := fun h ℓ ↦ mvstatProb L D h {ℓ}
      let K_D' : (X → Fin L) → Fin L → ℝ := fun h ℓ ↦ mvstatProb L D' h {ℓ}
      let K_t : (X → Fin L) → Fin L → ℝ := fun h ℓ ↦
        if D' ∈ queryBadSet 𝒟₀ D κ h then mvstatProb L D h {ℓ} else mvstatProb L D' h {ℓ}
      have hKD_nn : ∀ h ℓ, 0 ≤ K_D h ℓ := fun h ℓ ↦ mvstatProb_nonneg L D h {ℓ}
      have hKD'_nn : ∀ h ℓ, 0 ≤ K_D' h ℓ := fun h ℓ ↦ mvstatProb_nonneg L D' h {ℓ}
      have hKt_nn (h ℓ) : 0 ≤ K_t h ℓ := by dsimp only [K_t]; split_ifs <;> apply mvstatProb_nonneg
      have hKD_sum : ∀ h, ∑ ℓ : Fin L, K_D h ℓ = 1 := fun h ↦ sum_mvstatProb_singleton L D h
      have hKD'_sum : ∀ h, ∑ ℓ : Fin L, K_D' h ℓ = 1 := fun h ↦ sum_mvstatProb_singleton L D' h
      have hKt_sum (h) : ∑ ℓ : Fin L, K_t h ℓ = 1 := by
        dsimp only [K_t]; split_ifs <;> apply sum_mvstatProb_singleton
      have hP_nn := DetOneMStatAlg.transcriptProb_nonneg hKt_nn alg
      have hQ_nn := DetOneMStatAlg.transcriptProb_nonneg hKD_nn alg
      have hR_nn := DetOneMStatAlg.transcriptProb_nonneg hKD'_nn alg
      have hP1 := DetOneMStatAlg.sum_transcriptProb hKt_sum alg
      have hQ1 := DetOneMStatAlg.sum_transcriptProb hKD_sum alg
      have hR1 := DetOneMStatAlg.sum_transcriptProb hKD'_sum alg
      have hBC := DetOneMStatAlg.bhattacharyya_ge hKt_nn hKD_nn (by linarith)
        (fun h ↦ single_step_bhattacharyya_ge hD' (hsupp D' hD') h) alg
      have hbern : 1 - (m : ℝ) * ((1 / 2 : ℝ) * (L : ℝ) * κ ^ 2) ≤
          (1 - (1 / 2 : ℝ) * (L : ℝ) * κ ^ 2) ^ m := by
        have h := one_add_mul_le_pow (a := -((1 / 2 : ℝ) * (L : ℝ) * κ ^ 2)) (by linarith) m
        simpa [sub_eq_add_neg, mul_neg] using h
      have hhel_le : Real.sqrt (2 * (1 - ∑ y : Fin m → Fin L,
            Real.sqrt (alg.transcriptProb K_t y * alg.transcriptProb K_D y))) ≤
          Real.sqrt ((m : ℝ) * (L : ℝ) * κ ^ 2) := by
        apply Real.sqrt_le_sqrt
        linarith
      have htv_eval : |(∑ y : Fin m → Fin L, if alg.eval y = true then alg.transcriptProb K_t y
              else 0) - alg.acceptProb D| ≤ Real.sqrt ((m : ℝ) * (L : ℝ) * κ ^ 2) := by
        rw [DetOneMStatAlg.acceptProb_eq_sum_transcriptProb D alg]
        exact (abs_event_sub_le_sqrt_hellinger hP_nn hQ_nn hP1 hQ1
          (fun y ↦ alg.eval y = true)).trans hhel_le
      have htv_bad : (∑ y : Fin m → Fin L, if alg.hitsBad 𝒟₀ D D' κ y = true then
              alg.transcriptProb K_t y else 0) ≤
          (∑ y : Fin m → Fin L, if alg.hitsBad 𝒟₀ D D' κ y = true then
              alg.transcriptProb K_D y else 0) + Real.sqrt ((m : ℝ) * (L : ℝ) * κ ^ 2) := by
        have h := (abs_event_sub_le_sqrt_hellinger hP_nn hQ_nn hP1 hQ1
          (fun y ↦ alg.hitsBad 𝒟₀ D D' κ y = true)).trans hhel_le
        have hle := le_abs_self ((∑ y : Fin m → Fin L, if alg.hitsBad 𝒟₀ D D' κ y = true then
            alg.transcriptProb K_t y else 0) -
          (∑ y : Fin m → Fin L, if alg.hitsBad 𝒟₀ D D' κ y = true then
            alg.transcriptProb K_D y else 0))
        linarith
      have hhit_eq : (∑ y : Fin m → Fin L, if alg.hitsBad 𝒟₀ D D' κ y = true then
            alg.transcriptProb K_D' y else 0) =
          (∑ y : Fin m → Fin L, if alg.hitsBad 𝒟₀ D D' κ y = true then
            alg.transcriptProb K_t y else 0) := by
        have hcompl_eq : (∑ y : Fin m → Fin L, if ¬alg.hitsBad 𝒟₀ D D' κ y = true then
              alg.transcriptProb K_D' y else 0) =
            (∑ y : Fin m → Fin L, if ¬alg.hitsBad 𝒟₀ D D' κ y = true then
              alg.transcriptProb K_t y else 0) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          by_cases hb : alg.hitsBad 𝒟₀ D D' κ y = true
          · simp [hb]
          · simp only [hb]
            exact DetOneMStatAlg.transcriptProb_eq_of_not_hitsBad 𝒟₀ D D' κ alg y hb
        have hsplit (K : (X → Fin L) → Fin L → ℝ) (hsum : ∑ y, alg.transcriptProb K y = 1) :
            (∑ y : Fin m → Fin L,
              if alg.hitsBad 𝒟₀ D D' κ y = true then alg.transcriptProb K y else 0) +
            (∑ y : Fin m → Fin L,
              if ¬alg.hitsBad 𝒟₀ D D' κ y = true then alg.transcriptProb K y else 0) = 1 := by
          rw [← Finset.sum_add_distrib]
          have ht (y : Fin m → Fin L) :
              (if alg.hitsBad 𝒟₀ D D' κ y = true then alg.transcriptProb K y else 0) +
                (if ¬alg.hitsBad 𝒟₀ D D' κ y = true then alg.transcriptProb K y else 0) =
                alg.transcriptProb K y := by
            by_cases hy : alg.hitsBad 𝒟₀ D D' κ y = true <;> simp [hy]
          simp_rw [ht]
          exact hsum
        linarith [hsplit K_D' hR1, hsplit K_t hP1, hcompl_eq]
      have hcouple : |alg.acceptProb D' -
            (∑ y : Fin m → Fin L, if alg.eval y = true then alg.transcriptProb K_t y else 0)| ≤
          ∑ y : Fin m → Fin L, if alg.hitsBad 𝒟₀ D D' κ y = true then
            alg.transcriptProb K_t y else 0 := by
        rw [DetOneMStatAlg.acceptProb_eq_sum_transcriptProb D' alg,
          show (fun h ℓ ↦ mvstatProb L D' h {ℓ}) = K_D' from rfl, ← Finset.sum_sub_distrib]
        have hsplit (y : Fin m → Fin L) :
            (if alg.eval y = true then alg.transcriptProb K_D' y else 0) -
              (if alg.eval y = true then alg.transcriptProb K_t y else 0) =
            (if alg.eval y = true ∧ alg.hitsBad 𝒟₀ D D' κ y = true then
              alg.transcriptProb K_D' y else 0) -
              (if alg.eval y = true ∧ alg.hitsBad 𝒟₀ D D' κ y = true then
                alg.transcriptProb K_t y else 0) := by
          by_cases he : alg.eval y = true <;> by_cases hb : alg.hitsBad 𝒟₀ D D' κ y = true
          · simp [he, hb]
          · have hteq : alg.transcriptProb K_D' y = alg.transcriptProb K_t y :=
              DetOneMStatAlg.transcriptProb_eq_of_not_hitsBad 𝒟₀ D D' κ alg y hb
            simp [he, hb, hteq]
          · simp [he]
          · simp [he]
        simp_rw [hsplit, Finset.sum_sub_distrib]
        set A1 := ∑ y : Fin m → Fin L,
          if alg.eval y = true ∧ alg.hitsBad 𝒟₀ D D' κ y = true then
            alg.transcriptProb K_D' y else 0
        set A2 := ∑ y : Fin m → Fin L,
          if alg.eval y = true ∧ alg.hitsBad 𝒟₀ D D' κ y = true then
            alg.transcriptProb K_t y else 0
        set B := ∑ y : Fin m → Fin L,
          if alg.hitsBad 𝒟₀ D D' κ y = true then alg.transcriptProb K_t y else 0
        have hA1_nn : 0 ≤ A1 := Finset.sum_nonneg fun y _ ↦ by split_ifs <;> [exact hR_nn y; rfl]
        have hA2_nn : 0 ≤ A2 := Finset.sum_nonneg fun y _ ↦ by split_ifs <;> [exact hP_nn y; rfl]
        have hA1_le : A1 ≤ B := hhit_eq ▸ Finset.sum_le_sum fun y _ ↦ by
          by_cases hb : alg.hitsBad 𝒟₀ D D' κ y = true <;>
            by_cases he : alg.eval y = true <;> simp [he, hb, hR_nn y]
        have hA2_le : A2 ≤ B := Finset.sum_le_sum fun y _ ↦ by
          by_cases hb : alg.hitsBad 𝒟₀ D D' κ y = true <;>
            by_cases he : alg.eval y = true <;> simp [he, hb, hP_nn y]
        rw [abs_le]
        constructor <;> linarith
      have htri := abs_sub_le (alg.acceptProb D')
        (∑ y : Fin m → Fin L, if alg.eval y = true then alg.transcriptProb K_t y else 0)
        (alg.acceptProb D)
      linarith
    calc (∑ D' ∈ 𝒟₀, |alg.acceptProb D' - alg.acceptProb D|) / (𝒟₀.card : ℝ)
        ≤ (∑ D' ∈ 𝒟₀, ((∑ y : Fin m → Fin L,
              if alg.hitsBad 𝒟₀ D D' κ y = true then
                alg.transcriptProb (fun h ℓ ↦ mvstatProb L D h {ℓ}) y
              else 0) + 2 * Real.sqrt ((m : ℝ) * (L : ℝ) * κ ^ 2))) / (𝒟₀.card : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum hD'_bound) hD0pos.le
      _ = (∑ D' ∈ 𝒟₀, ∑ y : Fin m → Fin L,
              if alg.hitsBad 𝒟₀ D D' κ y = true then
                alg.transcriptProb (fun h ℓ ↦ mvstatProb L D h {ℓ}) y
              else 0) / (𝒟₀.card : ℝ) +
            2 * Real.sqrt ((m : ℝ) * (L : ℝ) * κ ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, add_div,
            mul_div_cancel_left₀ _ hD0pos.ne']
      _ ≤ (m : ℝ) * (L : ℝ) / (d : ℝ) + 2 * Real.sqrt ((m : ℝ) * (L : ℝ) * κ ^ 2) :=
          add_le_add (DetOneMStatAlg.avg_hitsBad_prob_le hd1 h𝒟₀ne hsupp hsd alg) le_rfl
  · -- When `(1 / 2) * L * κ² > 1` and `m ≥ 1`, `2 * √(m * L * κ²) > 2 > 1 ≥ |acc D' - acc D|`.
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
      have : 1 ≤ m := Nat.pos_of_ne_zero hm0
      exact_mod_cast this
    have hbig : 1 < (m : ℝ) * (L : ℝ) * κ ^ 2 := by
      have hgt : 1 < (1 / 2 : ℝ) * (L : ℝ) * κ ^ 2 := lt_of_not_ge hsmall
      nlinarith
    have hsqrt_gt1 : 1 ≤ Real.sqrt ((m : ℝ) * (L : ℝ) * κ ^ 2) :=
      Real.one_le_sqrt.mpr hbig.le
    have hle1 : (∑ D' ∈ 𝒟₀, |alg.acceptProb D' - alg.acceptProb D|) / (𝒟₀.card : ℝ) ≤ 1 := by
      rw [div_le_one hD0pos]
      calc ∑ D' ∈ 𝒟₀, |alg.acceptProb D' - alg.acceptProb D|
          ≤ ∑ _D' ∈ 𝒟₀, (1 : ℝ) := Finset.sum_le_sum fun D' _ ↦ by
            have h1 := hacc_bounds D'
            have h2 := hacc_bounds D
            rw [abs_le]
            constructor <;> linarith
        _ = (𝒟₀.card : ℝ) := by simp
    have hnn : 0 ≤ (m : ℝ) * (L : ℝ) / (d : ℝ) := by positivity
    linarith

/-- **Distributional `1-MSTAT(L)` query lower bound from statistical dimension**:
if $\mathrm{SDN}(\mathcal{B}(\mathcal{D}, D), \kappa) \ge d$ (with support inside
$D.\mathrm{support}$), $L \ge 1$, and $\kappa > 0$, then any randomized $m$-query `1-MSTAT(L)`
algorithm distinguishing $D$ from $\mathcal{D}$ with success probability at least $2/3$ satisfies
$m \cdot L \ge \min(d, 1/\kappa^2) / 144$. -/
theorem oneMStat_query_lower_bound_of_statDim {X : Type*} [Fintype X] {L m d : ℕ}
    {𝒟 : Set (PMF X)} {D : PMF X} {κ : ℝ} (hκ : 0 < κ) (hL : 1 ≤ L)
    (hsupp : ∀ D' ∈ 𝒟, D'.support ⊆ D.support)
    (hsd : HasStatDimAtLeast 𝒟 D κ d)
    {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (A : Ω → DetOneMStatAlg X L m)
    (href : (2 / 3 : ℝ) ≤ ∑ ω : Ω, (μ ω).toReal * (1 - (A ω).acceptProb D))
    (hplanted : ∀ D' ∈ 𝒟, (2 / 3 : ℝ) ≤ ∑ ω : Ω, (μ ω).toReal * (A ω).acceptProb D') :
    min (d : ℝ) (1 / κ ^ 2) / 144 ≤ (m : ℝ) * (L : ℝ) := by
  obtain ⟨hd1, 𝒟₀, h𝒟₀sub, h𝒟₀ne, h𝒟₀bound⟩ := hsd
  have hsupp0 : ∀ D' ∈ 𝒟₀, D'.support ⊆ D.support := fun D' hD' ↦ hsupp D' (h𝒟₀sub hD')
  have hD0pos : (0 : ℝ) < (𝒟₀.card : ℝ) := Nat.cast_pos.mpr h𝒟₀ne.card_pos
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have href_acc : ∑ ω : Ω, (μ ω).toReal * (A ω).acceptProb D ≤ 1 / 3 := by
    have hsum1 : ∑ ω : Ω, (μ ω).toReal * (1 - (A ω).acceptProb D) =
        1 - ∑ ω : Ω, (μ ω).toReal * (A ω).acceptProb D := by
      change pmfExpect μ (fun ω => 1 - (A ω).acceptProb D) =
        1 - pmfExpect μ (fun ω => (A ω).acceptProb D)
      rw [pmfExpect_sub, pmfExpect_const]
    linarith
  have havg_ge : (2 / 3 : ℝ) ≤
      (∑ D' ∈ 𝒟₀, ∑ ω : Ω, (μ ω).toReal * (A ω).acceptProb D') / (𝒟₀.card : ℝ) := by
    rw [le_div_iff₀ hD0pos]
    calc (2 / 3 : ℝ) * (𝒟₀.card : ℝ)
        = ∑ _D' ∈ 𝒟₀, (2 / 3 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ D' ∈ 𝒟₀, ∑ ω : Ω, (μ ω).toReal * (A ω).acceptProb D' :=
          Finset.sum_le_sum fun D' hD' ↦ hplanted D' (h𝒟₀sub hD')
  have hadv : (1 / 3 : ℝ) ≤
      (m : ℝ) * (L : ℝ) / (d : ℝ) + 2 * Real.sqrt ((m : ℝ) * (L : ℝ) * κ ^ 2) := by
    have hdiff_ge : (1 / 3 : ℝ) ≤
        (∑ D' ∈ 𝒟₀, ∑ ω : Ω, (μ ω).toReal * ((A ω).acceptProb D' - (A ω).acceptProb D)) /
          (𝒟₀.card : ℝ) := by
      have hconst : (∑ _D' ∈ 𝒟₀, ∑ ω : Ω, (μ ω).toReal * (A ω).acceptProb D) / (𝒟₀.card : ℝ) =
          ∑ ω : Ω, (μ ω).toReal * (A ω).acceptProb D := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hD0pos.ne']
      have hsub : (∑ D' ∈ 𝒟₀, ∑ ω : Ω, (μ ω).toReal * ((A ω).acceptProb D' - (A ω).acceptProb D)) /
            (𝒟₀.card : ℝ) =
          (∑ D' ∈ 𝒟₀, ∑ ω : Ω, (μ ω).toReal * (A ω).acceptProb D') / (𝒟₀.card : ℝ) -
            (∑ _D' ∈ 𝒟₀, ∑ ω : Ω, (μ ω).toReal * (A ω).acceptProb D) / (𝒟₀.card : ℝ) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, sub_div]
      linarith
    have hdiff_le :
        (∑ D' ∈ 𝒟₀, ∑ ω : Ω, (μ ω).toReal * ((A ω).acceptProb D' - (A ω).acceptProb D)) /
          (𝒟₀.card : ℝ) ≤
        (m : ℝ) * (L : ℝ) / (d : ℝ) + 2 * Real.sqrt ((m : ℝ) * (L : ℝ) * κ ^ 2) := by
      calc (∑ D' ∈ 𝒟₀, ∑ ω : Ω, (μ ω).toReal * ((A ω).acceptProb D' - (A ω).acceptProb D)) /
            (𝒟₀.card : ℝ)
          ≤ (∑ D' ∈ 𝒟₀, ∑ ω : Ω,
              (μ ω).toReal * |(A ω).acceptProb D' - (A ω).acceptProb D|) / (𝒟₀.card : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ hD0pos.le
            refine Finset.sum_le_sum fun D' _ ↦ Finset.sum_le_sum fun ω _ ↦
              mul_le_mul_of_nonneg_left (le_abs_self _) ENNReal.toReal_nonneg
        _ = ∑ ω : Ω, (μ ω).toReal *
              ((∑ D' ∈ 𝒟₀, |(A ω).acceptProb D' - (A ω).acceptProb D|) / (𝒟₀.card : ℝ)) := by
            rw [Finset.sum_comm, Finset.sum_div]
            refine Finset.sum_congr rfl fun ω _ ↦ by rw [← Finset.mul_sum, mul_div_assoc]
        _ ≤ ∑ ω : Ω, (μ ω).toReal *
              ((m : ℝ) * (L : ℝ) / (d : ℝ) + 2 * Real.sqrt ((m : ℝ) * (L : ℝ) * κ ^ 2)) :=
            Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
              (DetOneMStatAlg.avg_acceptProb_sub_le hd1 h𝒟₀ne hsupp0 h𝒟₀bound (A ω))
              ENNReal.toReal_nonneg
        _ = (m : ℝ) * (L : ℝ) / (d : ℝ) + 2 * Real.sqrt ((m : ℝ) * (L : ℝ) * κ ^ 2) := by
            rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal μ, one_mul]
    exact hdiff_ge.trans hdiff_le
  by_contra hlt
  push Not at hlt
  have h1 : (m : ℝ) * (L : ℝ) < (d : ℝ) / 144 :=
    lt_of_lt_of_le hlt (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have h2 : (m : ℝ) * (L : ℝ) < (1 / κ ^ 2) / 144 :=
    lt_of_lt_of_le hlt (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  have hterm1 : (m : ℝ) * (L : ℝ) / (d : ℝ) < 1 / 144 := by
    rw [div_lt_iff₀ hdpos]; linarith
  have hprod : (m : ℝ) * (L : ℝ) * κ ^ 2 < 1 / 144 := by
    have hκ2 : 0 < κ ^ 2 := sq_pos_of_pos hκ
    have := mul_lt_mul_of_pos_right h2 hκ2
    have hsimp : 1 / κ ^ 2 / 144 * κ ^ 2 = 1 / 144 := by field_simp [hκ2.ne']
    linarith
  have hterm2 : Real.sqrt ((m : ℝ) * (L : ℝ) * κ ^ 2) < 1 / 12 := by
    have := Real.sqrt_lt_sqrt (by positivity) hprod
    have h12 : Real.sqrt (1 / 144 : ℝ) = 1 / 12 := by
      rw [show (1 / 144 : ℝ) = (1 / 12) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  linarith


end Cslib.MachineLearning.StatisticalQuery
