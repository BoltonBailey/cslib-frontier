/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.MachineLearning.StatisticalQuery.VStatValid
public import CslibFrontier.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.Card
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# VSTAT Statistical Query Oracle and Statistical Dimension Lower Bounds

This module formalizes the variance-aware statistical query oracle `VSTAT(N)`, the
statistical dimension with average correlation `SDA`, and randomized adaptive query lower
bounds for distinguishing a family of distributions from a reference distribution, built on
`Cslib.ProbOracleComp`.

## Main definitions

* `Cslib.MachineLearning.StatisticalQuery.VStatQuery`: `[0, 1]`-valued query
  functions on a finite domain.
* `Cslib.MachineLearning.StatisticalQuery.VStatAlgorithm`: randomized adaptive
  oracle programs `ProbOracleComp (VStatSpec X) Bool`.
* `Cslib.MachineLearning.StatisticalQuery.vstatValid`: the true-variance `VSTAT(N)`
  validity condition `|v - E_D[f]| ≤ max(1 / N, √(Var_D[f] / N))`.
* `Cslib.MachineLearning.StatisticalQuery.vstatBernoulliValid`: the Bernoulli-variance
  `VSTAT(N)` validity condition using `μ (1 - μ)` in place of `Var_D[f]`.
* `Cslib.MachineLearning.StatisticalQuery.signedAvgCorr` and
  `Cslib.MachineLearning.StatisticalQuery.signedSda`: signed average pairwise correlation
  (squared $L^2(\mathcal{D}_0)$ norm of the mean relative density) and the resulting signed
  statistical dimension.
* `Cslib.MachineLearning.StatisticalQuery.absAvgCorr` and
  `Cslib.MachineLearning.StatisticalQuery.sda`: absolute-value average pairwise correlation and
  the resulting finite indexed-family statistical dimension (adapting
  Feldman–Grigorescu–Reyzin–Vempala–Xiao 2017, Definition 2.5 for a fixed family and Definition 3.6
  for average correlation, with a fixed indexed family `F : ι → PMF X` that may repeat
  distributions and dimension capped at `|ι|`).
* `Cslib.MachineLearning.StatisticalQuery.DistinguishesVStat`: randomized `VSTAT(N)`
  distinguishing with success probability at least `2 / 3`.

## Main results

* `Cslib.MachineLearning.StatisticalQuery.sq_vstat_lower_bound_of_signedSda` and
  `Cslib.MachineLearning.StatisticalQuery.sq_vstat_lower_bound_of_sda`: whenever
  `d ≤ signedSda D₀ F γ` (in particular whenever `d ≤ sda D₀ F γ` by the triangle inequality
  `sda_le_signedSda`) and `2 (N + 1) γ + (N γ)^2 ≤ 1`, any randomized `q`-query algorithm
  distinguishing `F` from `D₀` via `VSTAT(N)` satisfies `d ≤ 12 q`.
* `Cslib.MachineLearning.StatisticalQuery.sq_vstat_lower_bound_of_signedSda_fifth` and
  `Cslib.MachineLearning.StatisticalQuery.sq_vstat_lower_bound_of_sda_fifth`:
  specialization at `N = 1 / (5 γ)` for `0 < γ ≤ 1 / 10`.
* `Cslib.MachineLearning.StatisticalQuery.sq_vstatBernoulli_lower_bound_of_signedSda` and
  `Cslib.MachineLearning.StatisticalQuery.sq_vstatBernoulli_lower_bound_of_sda`:
  companion bound `d ≤ 6 q` for Bernoulli-variance `VSTAT(N)` when `2 N γ ≤ 1`, a finite
  indexed-family adaptation of Feldman–Grigorescu–Reyzin–Vempala–Xiao (2017, Theorem 3.7).

## Provenance, Variance Convention, and Oracle Quantification

* **Sources**: adapts Feldman, Grigorescu, Reyzin, Vempala, and Xiao
  [FeldmanGrigorescuReyzinVempalaXiao2017], *Statistical Algorithms and a Lower Bound for Detecting
  Planted Cliques* (J. ACM 64(2), Article 8, 2017, §2–3):
  - For the fixed-family SDA threshold (Definition 2.5) and average-correlation statistical
    dimension (Definition 3.6, which in the paper optimizes over finite sets of alternatives),
    this module fixes an indexed family `F : ι → PMF X` (which may repeat distributions) and caps
    the dimension at `|ι|`.
  - The Bernoulli-variance decision lower bound `sq_vstatBernoulli_lower_bound_of_sda` is a finite
    indexed-family adaptation of Theorem 3.7: Theorem 3.7 gives `q ≥ (2 α - 1) d` at `N = 1/(3 γ)`
    (`d / 3` at `α = 2 / 3`), whereas Lean establishes `d ≤ 6 q` (`q ≥ d / 6`) under per-input
    distinguishing guarantees, full support `∀ x, D₀ x ≠ 0`, and `2 N γ ≤ 1`.
  - The true-variance bound `sq_vstat_lower_bound_of_sda` is an adaptation using `Var_D[f]` with
    `2 (N + 1) γ + (N γ)² ≤ 1` and constant `12 q` in place of `6 q`.
* **Variance convention**: keeps both the true-variance predicate `vstatValid` (using
  `Var_D[f]`) and the standard Bernoulli-variance predicate `vstatBernoulliValid` (defined
  directly from `pmfExpect` and the shared `vstatTol` in `VStatValid.lean`), together with the
  explicit comparison `vstatValid.toBernoulli`.
* **Oracle quantification**: `DistinguishesVStat` and `DistinguishesVStatBernoulli` quantify
  universally over all valid deterministic answer functions `answer : VStatQuery X → ℝ` for the
  reference distribution `D₀` and every `F i`, requiring randomized adaptive `ProbOracleComp`
  programs to succeed with probability at least `2 / 3`.
-/

public section

namespace Cslib.MachineLearning.StatisticalQuery

open Finset Cslib
open scoped BigOperators ENNReal

/-- A `[0, 1]`-valued statistical query on a domain `X`. -/
@[ext]
structure VStatQuery (X : Type) where
  /-- The underlying query function `X → ℝ`. -/
  toFun : X → ℝ
  /-- Query values lie in `[0, 1]`. -/
  mem_Icc' : ∀ x, 0 ≤ toFun x ∧ toFun x ≤ 1

/-- Coercion from a `VStatQuery` to its underlying function. -/
instance (X : Type) : CoeFun (VStatQuery X) (fun _ => X → ℝ) := ⟨VStatQuery.toFun⟩

/-- Every value of a `VStatQuery` is nonnegative. -/
theorem VStatQuery.nonneg {X : Type} (f : VStatQuery X) (x : X) : 0 ≤ f x :=
  (f.mem_Icc' x).1

/-- Every value of a `VStatQuery` is at most `1`. -/
theorem VStatQuery.le_one {X : Type} (f : VStatQuery X) (x : X) : f x ≤ 1 :=
  (f.mem_Icc' x).2

/-- Oracle specification for `VSTAT`: each `[0, 1]`-valued query receives a real answer. -/
abbrev VStatSpec (X : Type) : OracleSpec (VStatQuery X) := fun _ => ℝ

/-- A randomized statistical query decision algorithm making calls to `VSTAT`. -/
abbrev VStatAlgorithm (X : Type) := ProbOracleComp (VStatSpec X) Bool

section FiniteDomain

variable {X : Type} [Fintype X]

/-- Variance of `f : X → ℝ` under a discrete distribution `D : PMF X`. -/
noncomputable def varPMF (D : PMF X) (f : X → ℝ) : ℝ :=
  ∑ x, (D x).toReal * (f x - pmfExpect D f) ^ 2

/-- Expectation of a `[0, 1]`-valued query lies in `[0, 1]`. -/
theorem pmfExpect_mem_Icc (D : PMF X) (f : VStatQuery X) :
    0 ≤ pmfExpect D f ∧ pmfExpect D f ≤ 1 := by
  constructor
  · exact sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (f.nonneg x)
  · calc
      pmfExpect D f ≤ ∑ x, (D x).toReal * 1 :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (f.le_one x) ENNReal.toReal_nonneg
      _ = 1 := by simp only [mul_one, Cslib.Probability.PMF.sum_toReal]

/-- Variance is always nonnegative. -/
theorem varPMF_nonneg (D : PMF X) (f : X → ℝ) : 0 ≤ varPMF D f :=
  sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Variance of a `[0, 1]`-valued function is at most `μ (1 - μ)`. -/
theorem varPMF_le_mul_one_sub (D : PMF X) (f : VStatQuery X) :
    varPMF D f ≤ pmfExpect D f * (1 - pmfExpect D f) := by
  set μ := pmfExpect D f
  have h1 : varPMF D f = pmfExpect D (fun x => (f x) ^ 2) - μ ^ 2 := by
    have hexp :
        ∑ x, (D x).toReal * (f x - μ) ^ 2 =
          ∑ x, (D x).toReal * (f x) ^ 2 - 2 * μ * ∑ x, (D x).toReal * f x +
            μ ^ 2 * ∑ x, (D x).toReal := by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      ring
    rw [varPMF, hexp, Cslib.Probability.PMF.sum_toReal]
    change pmfExpect D (fun x => (f x) ^ 2) - 2 * μ * μ + μ ^ 2 * 1 = _
    ring
  have h2 : pmfExpect D (fun x => (f x) ^ 2) ≤ μ := by
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    nlinarith [f.nonneg x, f.le_one x]
  rw [h1]
  nlinarith

/-- Parallel-axis identity:
$\mathbb{E}_D[(f - c)^2] = \mathrm{Var}_D(f) + (\mathbb{E}_D[f] - c)^2$. -/
theorem pmfExpect_sub_sq (D : PMF X) (f : X → ℝ) (c : ℝ) :
    pmfExpect D (fun x => (f x - c) ^ 2) = varPMF D f + (pmfExpect D f - c) ^ 2 := by
  set μ := pmfExpect D f
  have hcross : ∑ x, (D x).toReal * (f x - μ) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    exact sub_self μ
  calc
    pmfExpect D (fun x => (f x - c) ^ 2)
        = ∑ x, (D x).toReal * (f x - μ) ^ 2 +
            2 * (μ - c) * ∑ x, (D x).toReal * (f x - μ) +
            (μ - c) ^ 2 * ∑ x, (D x).toReal := by
          simp only [pmfExpect, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun x _ => ?_
          ring
    _ = varPMF D f + (μ - c) ^ 2 := by
          rw [hcross, Cslib.Probability.PMF.sum_toReal, varPMF]
          ring

/-- Validity of an answer `v` from the variance-based oracle `VSTAT(N)` on distribution `D`
and query `f`. -/
def vstatValid (D : PMF X) (N : ℝ) (f : VStatQuery X) (v : ℝ) : Prop :=
  |v - pmfExpect D f| ≤ max (1 / N) (Real.sqrt (varPMF D f / N))

/-- Validity of an answer `v` from the standard Bernoulli-variance `VSTAT(N)` oracle using
$\mu(1 - \mu)$ in place of $\mathrm{Var}_D[f]$, built from `pmfExpect` and the shared `vstatTol`
in `VStatValid.lean`. -/
def vstatBernoulliValid (D : PMF X) (N : ℝ) (f : VStatQuery X) (v : ℝ) : Prop :=
  |v - pmfExpect D f| ≤ vstatTol (pmfExpect D f) N

/-- Every valid answer for the variance-based `VSTAT(N)` oracle is valid for the
Bernoulli-variance `VSTAT(N)` oracle. -/
theorem vstatValid.toBernoulli {D : PMF X} {N : ℝ} (hN : 0 ≤ N) {f : VStatQuery X} {v : ℝ}
    (hv : vstatValid D N f v) : vstatBernoulliValid D N f v := by
  change |v - pmfExpect D f| ≤ vstatTol (pmfExpect D f) N
  refine hv.trans (max_le_max_left _ ?_)
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (varPMF_le_mul_one_sub D f) hN)

/-- The true expectation `pmfExpect D f` is always a valid `VSTAT(N)` answer when `0 ≤ N`. -/
theorem vstatValid_pmfExpect (D : PMF X) {N : ℝ} (hN : 0 ≤ N) (f : VStatQuery X) :
    vstatValid D N f (pmfExpect D f) := by
  simp only [vstatValid, sub_self, abs_zero]
  exact le_trans (by positivity) (le_max_left _ _)

/-- The relative density $\widehat{D}(x) = D(x) / D_0(x) - 1$ with respect to `D₀`. -/
noncomputable def relDensity (D₀ D : PMF X) (x : X) : ℝ :=
  (D x).toReal / (D₀ x).toReal - 1

omit [Fintype X] in
/-- Pointwise evaluation of `relDensity`. -/
theorem relDensity_apply (D₀ D : PMF X) (x : X) :
    relDensity D₀ D x = (D x).toReal / (D₀ x).toReal - 1 := by
  unfold relDensity; rfl

/-- The $L^2(\mathcal{D}_0)$ inner product $\langle f, g \rangle_{\mathcal{D}_0}$ weighted
by `D₀`. -/
noncomputable def innerD0 (D₀ : PMF X) (f g : X → ℝ) : ℝ :=
  ∑ x, (D₀ x).toReal * (f x * g x)

/-- Evaluation of `innerD0`. -/
theorem innerD0_apply (D₀ : PMF X) (f g : X → ℝ) :
    innerD0 D₀ f g = ∑ x, (D₀ x).toReal * (f x * g x) := by
  unfold innerD0; rfl

/-- Signed average pairwise correlation of a subfamily `A` under reference distribution `D₀`:
$$\frac{1}{|A|^2} \sum_{i, j \in A} \langle \widehat{D}_i, \widehat{D}_j \rangle_{\mathcal{D}_0}
  = \left\| \frac{1}{|A|} \sum_{i \in A} \widehat{D}_i \right\|_{L^2(\mathcal{D}_0)}^2.$$
Unlike the published absolute-value average correlation `absAvgCorr`, opposite deviations can
cancel (for example, for uniform `D₀` on two points and the two point masses as alternatives,
`signedAvgCorr = 0` whereas `absAvgCorr = 1`). -/
noncomputable def signedAvgCorr {ι : Type*} (D₀ : PMF X) (F : ι → PMF X) (A : Finset ι) : ℝ :=
  (∑ i ∈ A, ∑ j ∈ A, innerD0 D₀ (relDensity D₀ (F i)) (relDensity D₀ (F j))) / (A.card : ℝ) ^ 2

/-- Evaluation of `signedAvgCorr`. -/
theorem signedAvgCorr_apply {ι : Type*} (D₀ : PMF X) (F : ι → PMF X) (A : Finset ι) :
    signedAvgCorr D₀ F A =
      (∑ i ∈ A, ∑ j ∈ A, innerD0 D₀ (relDensity D₀ (F i)) (relDensity D₀ (F j))) /
        (A.card : ℝ) ^ 2 := by
  unfold signedAvgCorr; rfl

/-- Published absolute-value average pairwise correlation of a subfamily `A` under `D₀`
(Feldman–Grigorescu–Reyzin–Vempala–Xiao 2017, Definition 3.6):
$$\frac{1}{|A|^2} \sum_{i, j \in A}
  \bigl|\langle \widehat{D}_i, \widehat{D}_j \rangle_{\mathcal{D}_0}\bigr|.$$ -/
noncomputable def absAvgCorr {ι : Type*} (D₀ : PMF X) (F : ι → PMF X) (A : Finset ι) : ℝ :=
  (∑ i ∈ A, ∑ j ∈ A, |innerD0 D₀ (relDensity D₀ (F i)) (relDensity D₀ (F j))|) / (A.card : ℝ) ^ 2

/-- Evaluation of `absAvgCorr`. -/
theorem absAvgCorr_apply {ι : Type*} (D₀ : PMF X) (F : ι → PMF X) (A : Finset ι) :
    absAvgCorr D₀ F A =
      (∑ i ∈ A, ∑ j ∈ A, |innerD0 D₀ (relDensity D₀ (F i)) (relDensity D₀ (F j))|) /
        (A.card : ℝ) ^ 2 := by
  unfold absAvgCorr; rfl

/-- By the triangle inequality, the signed average correlation is at most the published
absolute-value average correlation on every subfamily `A`. -/
theorem signedAvgCorr_le_absAvgCorr {ι : Type*} (D₀ : PMF X) (F : ι → PMF X) (A : Finset ι) :
    signedAvgCorr D₀ F A ≤ absAvgCorr D₀ F A := by
  unfold signedAvgCorr absAvgCorr
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => sum_le_sum fun j _ => le_abs_self _) (sq_nonneg _)

/-- Shared threshold predicate for a subfamily score `score : Finset ι → ℝ`. -/
private def HasScoreSDA {ι : Type*} [Fintype ι] (score : Finset ι → ℝ) (γ : ℝ) (d : ℕ) : Prop :=
  ∀ A : Finset ι, (Fintype.card ι : ℝ) ≤ (d : ℝ) * (A.card : ℝ) → A.Nonempty → score A ≤ γ

/-- Shared capped supremum for a subfamily score `score : Finset ι → ℝ`. -/
private noncomputable def scoreSda {ι : Type*} [Fintype ι] (score : Finset ι → ℝ) (γ : ℝ) : ℕ :=
  sSup {d : ℕ | d ≤ Fintype.card ι ∧ HasScoreSDA score γ d}

/-- `0` always satisfies `HasScoreSDA`, since a nonempty subfamily forces `|ι| > 0`. -/
private theorem hasScoreSDA_zero {ι : Type*} [Fintype ι] (score : Finset ι → ℝ) (γ : ℝ) :
    HasScoreSDA score γ 0 := by
  intro A hA hAne
  have hcard0 : Fintype.card ι = 0 := by
    have : (Fintype.card ι : ℝ) ≤ 0 := by simpa using hA
    exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
  have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard0
  exact False.elim (IsEmpty.false hAne.choose)

private theorem le_scoreSda {ι : Type*} [Fintype ι] {score : Finset ι → ℝ} {γ : ℝ} {d : ℕ}
    (hdm : d ≤ Fintype.card ι) (hd : HasScoreSDA score γ d) : d ≤ scoreSda score γ :=
  le_csSup ⟨Fintype.card ι, fun _ hk => hk.1⟩ ⟨hdm, hd⟩

private theorem HasScoreSDA.mono {ι : Type*} [Fintype ι] {score : Finset ι → ℝ} {γ : ℝ}
    {d d' : ℕ} (hd : HasScoreSDA score γ d) (hdd' : d' ≤ d) : HasScoreSDA score γ d' := by
  intro A hA hAne
  apply hd A _ hAne
  have : (d' : ℝ) ≤ d := Nat.cast_le.mpr hdd'
  nlinarith [Nat.cast_nonneg (α := ℝ) A.card]

private theorem hasScoreSDA_scoreSda {ι : Type*} [Fintype ι] (score : Finset ι → ℝ) (γ : ℝ) :
    HasScoreSDA score γ (scoreSda score γ) :=
  (Nat.sSup_mem (s := {d : ℕ | d ≤ Fintype.card ι ∧ HasScoreSDA score γ d})
    ⟨0, Nat.zero_le _, hasScoreSDA_zero score γ⟩
    ⟨Fintype.card ι, fun _ hk => hk.1⟩).2

private theorem scoreSda_mono {ι : Type*} [Fintype ι] {score₁ score₂ : Finset ι → ℝ}
    (h : ∀ A : Finset ι, score₁ A ≤ score₂ A) (γ : ℝ) :
    scoreSda score₂ γ ≤ scoreSda score₁ γ :=
  csSup_le_csSup ⟨Fintype.card ι, fun _ hk => hk.1⟩
    ⟨0, Nat.zero_le _, hasScoreSDA_zero score₂ γ⟩
    fun _ ⟨hdm, hd⟩ => ⟨hdm, fun A hA hAne => (h A).trans (hd A hA hAne)⟩

/-- Signed-correlation variant of `HasSDA`: every nonempty subfamily `A` of size at least
`|ι| / d` has `signedAvgCorr D₀ F A ≤ γ`. -/
def HasSignedSDA {ι : Type*} [Fintype ι] (D₀ : PMF X) (F : ι → PMF X) (γ : ℝ) (d : ℕ) : Prop :=
  HasScoreSDA (signedAvgCorr D₀ F) γ d

/-- Characterization of `HasSignedSDA`. -/
theorem hasSignedSDA_iff {ι : Type*} [Fintype ι] (D₀ : PMF X) (F : ι → PMF X) (γ : ℝ) (d : ℕ) :
    HasSignedSDA D₀ F γ d ↔
      ∀ A : Finset ι, (Fintype.card ι : ℝ) ≤ (d : ℝ) * (A.card : ℝ) → A.Nonempty →
        signedAvgCorr D₀ F A ≤ γ := Iff.rfl

/-- Signed statistical dimension with average correlation for a family `F` against `D₀`,
capped at `|ι|` so that the supremum is always attained. -/
noncomputable def signedSda {ι : Type*} [Fintype ι] (D₀ : PMF X) (F : ι → PMF X) (γ : ℝ) : ℕ :=
  scoreSda (signedAvgCorr D₀ F) γ

/-- Any `d ≤ |ι|` witnessing `HasSignedSDA D₀ F γ d` gives `d ≤ signedSda D₀ F γ`. -/
theorem le_signedSda {ι : Type*} [Fintype ι] {D₀ : PMF X} {F : ι → PMF X} {γ : ℝ} {d : ℕ}
    (hdm : d ≤ Fintype.card ι) (hd : HasSignedSDA D₀ F γ d) : d ≤ signedSda D₀ F γ :=
  le_scoreSda hdm hd

/-- Monotonicity: `HasSignedSDA` is preserved when shrinking `d`. -/
theorem HasSignedSDA.mono {ι : Type*} [Fintype ι] {D₀ : PMF X} {F : ι → PMF X} {γ : ℝ}
    {d d' : ℕ} (hd : HasSignedSDA D₀ F γ d) (hdd' : d' ≤ d) : HasSignedSDA D₀ F γ d' :=
  HasScoreSDA.mono hd hdd'

/-- `signedSda` satisfies `HasSignedSDA` (attained supremum). -/
theorem hasSignedSDA_signedSda {ι : Type*} [Fintype ι] (D₀ : PMF X) (F : ι → PMF X) (γ : ℝ) :
    HasSignedSDA D₀ F γ (signedSda D₀ F γ) :=
  hasScoreSDA_scoreSda (signedAvgCorr D₀ F) γ

/-- Every `d ≤ signedSda D₀ F γ` satisfies `HasSignedSDA D₀ F γ d`. -/
theorem hasSignedSDA_of_le_signedSda {ι : Type*} [Fintype ι] {D₀ : PMF X} {F : ι → PMF X}
    {γ : ℝ} {d : ℕ} (hd : d ≤ signedSda D₀ F γ) : HasSignedSDA D₀ F γ d :=
  (hasSignedSDA_signedSda D₀ F γ).mono hd

/-- Finite indexed-family statistical dimension predicate (adapting
Feldman–Grigorescu–Reyzin–Vempala–Xiao 2017, Definitions 2.5 and 3.6): every nonempty subfamily `A`
of size at least `|ι| / d` has absolute-value average correlation `absAvgCorr D₀ F A ≤ γ`. -/
def HasSDA {ι : Type*} [Fintype ι] (D₀ : PMF X) (F : ι → PMF X) (γ : ℝ) (d : ℕ) : Prop :=
  HasScoreSDA (absAvgCorr D₀ F) γ d

/-- Characterization of `HasSDA`. -/
theorem hasSDA_iff {ι : Type*} [Fintype ι] (D₀ : PMF X) (F : ι → PMF X) (γ : ℝ) (d : ℕ) :
    HasSDA D₀ F γ d ↔
      ∀ A : Finset ι, (Fintype.card ι : ℝ) ≤ (d : ℝ) * (A.card : ℝ) → A.Nonempty →
        absAvgCorr D₀ F A ≤ γ := Iff.rfl

/-- The absolute-value SDA bound implies the signed-correlation bound on every subfamily. -/
theorem HasSDA.toSigned {ι : Type*} [Fintype ι] {D₀ : PMF X} {F : ι → PMF X} {γ : ℝ} {d : ℕ}
    (h : HasSDA D₀ F γ d) : HasSignedSDA D₀ F γ d := fun A hA hAne =>
  (signedAvgCorr_le_absAvgCorr D₀ F A).trans (h A hA hAne)

/-- Finite indexed-family statistical dimension with average correlation `sda D₀ F γ` (adapting
Feldman–Grigorescu–Reyzin–Vempala–Xiao 2017, Definitions 2.5 and 3.6), capped at `|ι|` so that the
supremum is always attained. -/
noncomputable def sda {ι : Type*} [Fintype ι] (D₀ : PMF X) (F : ι → PMF X) (γ : ℝ) : ℕ :=
  scoreSda (absAvgCorr D₀ F) γ

/-- Any `d ≤ |ι|` witnessing `HasSDA D₀ F γ d` gives a lower bound `d ≤ sda D₀ F γ`. -/
theorem le_sda {ι : Type*} [Fintype ι] {D₀ : PMF X} {F : ι → PMF X} {γ : ℝ} {d : ℕ}
    (hdm : d ≤ Fintype.card ι) (hd : HasSDA D₀ F γ d) : d ≤ sda D₀ F γ :=
  le_scoreSda hdm hd

/-- Monotonicity: `HasSDA` is preserved when shrinking `d`. -/
theorem HasSDA.mono {ι : Type*} [Fintype ι] {D₀ : PMF X} {F : ι → PMF X} {γ : ℝ} {d d' : ℕ}
    (hd : HasSDA D₀ F γ d) (hdd' : d' ≤ d) : HasSDA D₀ F γ d' :=
  HasScoreSDA.mono hd hdd'

/-- `sda` satisfies `HasSDA` (attained supremum). -/
theorem hasSDA_sda {ι : Type*} [Fintype ι] (D₀ : PMF X) (F : ι → PMF X) (γ : ℝ) :
    HasSDA D₀ F γ (sda D₀ F γ) :=
  hasScoreSDA_scoreSda (absAvgCorr D₀ F) γ

/-- Every `d ≤ sda D₀ F γ` satisfies `HasSDA D₀ F γ d`. -/
theorem hasSDA_of_le_sda {ι : Type*} [Fintype ι] {D₀ : PMF X} {F : ι → PMF X} {γ : ℝ} {d : ℕ}
    (hd : d ≤ sda D₀ F γ) : HasSDA D₀ F γ d :=
  (hasSDA_sda D₀ F γ).mono hd

/-- The absolute-value statistical dimension `sda` is at most the signed statistical dimension
`signedSda`. -/
theorem sda_le_signedSda {ι : Type*} [Fintype ι] (D₀ : PMF X) (F : ι → PMF X) (γ : ℝ) :
    sda D₀ F γ ≤ signedSda D₀ F γ :=
  scoreSda_mono (signedAvgCorr_le_absAvgCorr D₀ F) γ

/-- Acceptance probability of a randomized VSTAT algorithm against a deterministic oracle
answering each query `f` by `answer f`. -/
noncomputable def acceptProbVStat (answer : VStatQuery X → ℝ)
    (A : ProbOracleComp (VStatSpec X) Bool) : ℝ :=
  (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (answer q)))
    A true).toReal

/-- A randomized VSTAT algorithm distinguishes the family `F` from `D₀` with success probability
at least `2/3` against `VSTAT(N)` if it accepts with probability at most `1/3` against every
valid deterministic `VSTAT(N)` oracle for `D₀`, and with probability at least `2/3` against
every valid deterministic `VSTAT(N)` oracle for each `F i`. -/
def DistinguishesVStat {ι : Type*} (A : VStatAlgorithm X) (D₀ : PMF X) (F : ι → PMF X)
    (N : ℝ) : Prop :=
  (∀ answer : VStatQuery X → ℝ, (∀ f, vstatValid D₀ N f (answer f)) →
      acceptProbVStat answer A ≤ 1 / 3) ∧
  (∀ i : ι, ∀ answer : VStatQuery X → ℝ, (∀ f, vstatValid (F i) N f (answer f)) →
      2 / 3 ≤ acceptProbVStat answer A)

/-- Companion distinguishing predicate for Bernoulli-variance `VSTAT(N)`. -/
def DistinguishesVStatBernoulli {ι : Type*} (A : VStatAlgorithm X) (D₀ : PMF X) (F : ι → PMF X)
    (N : ℝ) : Prop :=
  (∀ answer : VStatQuery X → ℝ, (∀ f, vstatBernoulliValid D₀ N f (answer f)) →
      acceptProbVStat answer A ≤ 1 / 3) ∧
  (∀ i : ι, ∀ answer : VStatQuery X → ℝ, (∀ f, vstatBernoulliValid (F i) N f (answer f)) →
      2 / 3 ≤ acceptProbVStat answer A)

/-- Signed average correlation equals the `L²(D₀)` squared norm of the average relative density. -/
private theorem signedAvgCorr_eq_expect_sq {ι : Type*} (D₀ : PMF X) (F : ι → PMF X)
    {A : Finset ι} (hA : A.Nonempty) :
    signedAvgCorr D₀ F A =
      ∑ x, (D₀ x).toReal * ((∑ i ∈ A, relDensity D₀ (F i) x) / (A.card : ℝ)) ^ 2 := by
  have hcard : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  simp only [signedAvgCorr, innerD0, div_pow, ← mul_div_assoc, ← sum_div]
  congr 1
  calc
    ∑ i ∈ A, ∑ j ∈ A, ∑ x, (D₀ x).toReal * (relDensity D₀ (F i) x * relDensity D₀ (F j) x)
        = ∑ i ∈ A, ∑ x, ∑ j ∈ A,
            (D₀ x).toReal * (relDensity D₀ (F i) x * relDensity D₀ (F j) x) := by
          refine sum_congr rfl fun i _ => ?_
          rw [sum_comm]
    _ = ∑ x, ∑ i ∈ A, ∑ j ∈ A,
            (D₀ x).toReal * (relDensity D₀ (F i) x * relDensity D₀ (F j) x) := by
          rw [sum_comm]
    _ = ∑ x, (D₀ x).toReal * (∑ i ∈ A, relDensity D₀ (F i) x) ^ 2 := by
          refine sum_congr rfl fun x _ => ?_
          rw [sq, sum_mul, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum, mul_sum]

/-- Cauchy-Schwarz inequality in `L²(D₀)`. -/
private theorem innerD0_sq_le (D₀ : PMF X) (f g : X → ℝ) :
    (innerD0 D₀ f g) ^ 2 ≤ innerD0 D₀ f f * innerD0 D₀ g g := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset X)
    (fun x => Real.sqrt (D₀ x).toReal * f x)
    (fun x => Real.sqrt (D₀ x).toReal * g x)
  have h1 :
      ∑ x, (Real.sqrt (D₀ x).toReal * f x) * (Real.sqrt (D₀ x).toReal * g x) =
        innerD0 D₀ f g := by
    refine sum_congr rfl fun x _ => ?_
    have hsq := Real.mul_self_sqrt (ENNReal.toReal_nonneg (a := D₀ x))
    linear_combination (f x * g x) * hsq
  have h2 (u : X → ℝ) :
      ∑ x, (Real.sqrt (D₀ x).toReal * u x) ^ 2 = innerD0 D₀ u u := by
    refine sum_congr rfl fun x _ => ?_
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, sq]
  rw [h1, h2 f, h2 g] at hcs
  exact hcs

/-- Difference of expectations between `D` and `D₀` as an `L²(D₀)` inner product with
`relDensity D₀ D`, assuming `D₀` has full support. -/
private theorem pmfExpect_sub_eq_innerD0 {D₀ : PMF X} (hD₀ : ∀ x, D₀ x ≠ 0)
    (D : PMF X) (g : X → ℝ) :
    pmfExpect D g - pmfExpect D₀ g = innerD0 D₀ g (relDensity D₀ D) := by
  simp only [pmfExpect, innerD0, relDensity, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  have hpos : (D₀ x).toReal ≠ 0 :=
    (ENNReal.toReal_pos (hD₀ x) (D₀.apply_ne_top x)).ne'
  field_simp [hpos]

/-- Averaged difference of expectations against the average relative density over a nonempty
subfamily `A`. -/
private theorem avg_pmfExpect_sub_sq_le {ι : Type*} {D₀ : PMF X} (hD₀ : ∀ x, D₀ x ≠ 0)
    (F : ι → PMF X) {A : Finset ι} (hA : A.Nonempty) (g : X → ℝ) :
    ((∑ i ∈ A, (pmfExpect (F i) g - pmfExpect D₀ g)) / (A.card : ℝ)) ^ 2 ≤
      innerD0 D₀ g g * signedAvgCorr D₀ F A := by
  have hcard : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  let h : X → ℝ := fun x => (∑ i ∈ A, relDensity D₀ (F i) x) / (A.card : ℝ)
  have hmean :
      (∑ i ∈ A, (pmfExpect (F i) g - pmfExpect D₀ g)) / (A.card : ℝ) = innerD0 D₀ g h := by
    simp_rw [pmfExpect_sub_eq_innerD0 hD₀, innerD0, h]
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum, ← mul_sum, mul_div_assoc, mul_div_assoc]
  have hhh : innerD0 D₀ h h = signedAvgCorr D₀ F A := by
    rw [signedAvgCorr_eq_expect_sq D₀ F hA]
    refine sum_congr rfl fun x _ => ?_
    simp [h, sq]
  rw [hmean, ← hhh]
  exact innerD0_sq_le D₀ g h

/-- Median split of a finite set along a real-valued key: any finite set `S` of cardinality `r ≥ 1`
splits into subsets `B, T ⊆ S` of cardinalities at least `r / 2` separated by a threshold `M`. -/
private theorem exists_median_split {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (key : ι → ℝ) :
    ∃ M : ℝ, ∃ B T : Finset ι,
      B ⊆ S ∧ T ⊆ S ∧ B.Nonempty ∧ T.Nonempty ∧
      S.card ≤ 2 * B.card ∧ S.card ≤ 2 * T.card ∧
      (∀ i ∈ B, key i ≤ M) ∧ (∀ i ∈ T, M ≤ key i) := by
  classical
  let le : ι → ι → Bool := fun a b => decide (key a ≤ key b)
  let L : List ι := S.toList.mergeSort le
  have hperm : L.Perm S.toList := List.mergeSort_perm S.toList le
  have hlen : L.length = S.card := by rw [hperm.length_eq, Finset.length_toList]
  have hpos : 0 < L.length := by rw [hlen]; exact hS.card_pos
  have hnodup : L.Nodup := hperm.nodup_iff.mpr S.nodup_toList
  have hsorted : L.Pairwise (fun a b => key a ≤ key b) := by
    have hpw := List.pairwise_mergeSort (le := le)
      (fun a b c hab hbc => by
        simp only [le, decide_eq_true_eq] at hab hbc ⊢
        exact hab.trans hbc)
      (fun a b => by
        simp only [le, Bool.or_eq_true, decide_eq_true_eq]
        exact le_total (key a) (key b))
      S.toList
    exact hpw.imp fun h => by simpa only [le, decide_eq_true_eq] using h
  let k := (L.length - 1) / 2
  have hklt : k < L.length := by omega
  let M := key L[k]
  let L₁ := L.take (k + 1)
  let L₂ := L.drop k
  refine ⟨M, L₁.toFinset, L₂.toFinset, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact Finset.mem_toList.mp (hperm.mem_iff.mp (List.mem_of_mem_take (List.mem_toFinset.mp hx)))
  · intro x hx
    exact Finset.mem_toList.mp (hperm.mem_iff.mp (List.mem_of_mem_drop (List.mem_toFinset.mp hx)))
  · refine ⟨L[0], List.mem_toFinset.mpr ?_⟩
    exact List.mem_take_iff_getElem.mpr ⟨0, by omega, rfl⟩
  · refine ⟨L[k], List.mem_toFinset.mpr ?_⟩
    exact List.mem_drop_iff_getElem.mpr ⟨0, by omega, by simp⟩
  · rw [List.toFinset_card_of_nodup (hnodup.take), List.length_take, min_eq_left (by omega),
      ← hlen]
    omega
  · rw [List.toFinset_card_of_nodup (hnodup.drop), List.length_drop, ← hlen]
    omega
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp (List.mem_toFinset.mp hx)
    have hjk : j ≤ k := by omega
    rcases hjk.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hsorted j k (by omega) hklt hlt
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.mp (List.mem_toFinset.mp hx)
    rcases Nat.eq_zero_or_pos j with rfl | hposj
    · simp [M]
    · exact List.pairwise_iff_getElem.mp hsorted k (k + j) hklt (by omega) (by omega)

/-- Single-query bad-set bound for the variance-based `VSTAT(N)` oracle via median splitting:
at most `2 m / d` distributions in `F` reject `pmfExpect D₀ f` on the upper side, whenever
`2 (N + 1) γ + (N γ)² ≤ 1`. -/
private theorem card_vstat_bad_pos_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {D₀ : PMF X} (hD₀ : ∀ x, D₀ x ≠ 0) (F : ι → PMF X) {γ N : ℝ} {d : ℕ}
    (hγ : 0 ≤ γ) (hN : 0 < N) (hcond : 2 * (N + 1) * γ + (N * γ) ^ 2 ≤ 1)
    (hsda : HasSignedSDA D₀ F γ d) (f : VStatQuery X) :
    (((univ : Finset ι).filter fun i =>
        max (1 / N) (Real.sqrt (varPMF (F i) f / N)) <
          pmfExpect (F i) f - pmfExpect D₀ f).card : ℝ) * (d : ℝ) ≤
      2 * (Fintype.card ι : ℝ) := by
  classical
  set S : Finset ι := (univ : Finset ι).filter fun i =>
    max (1 / N) (Real.sqrt (varPMF (F i) f / N)) < pmfExpect (F i) f - pmfExpect D₀ f
  by_contra hgt
  push Not at hgt
  have hcardpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hSpos : 0 < S.card := by
    by_contra h0
    have hS0 : S.card = 0 := by omega
    rw [hS0, Nat.cast_zero, zero_mul] at hgt
    linarith
  have hdpos : (0 : ℝ) < (d : ℝ) := by
    by_contra h0
    have hd0 : d = 0 := by
      have : (d : ℝ) ≤ 0 := not_lt.mp h0
      exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
    rw [hd0, Nat.cast_zero, mul_zero] at hgt
    linarith
  obtain ⟨M, B, T, hBS, hTS, hBne, hTne, hBcard, hTcard, hBmax, hTmin⟩ :=
    exists_median_split S (Finset.card_pos.mp hSpos) (fun i => pmfExpect (F i) f - pmfExpect D₀ f)
  have hBsize : (Fintype.card ι : ℝ) ≤ (d : ℝ) * (B.card : ℝ) := by
    have h1 : (S.card : ℝ) ≤ 2 * (B.card : ℝ) := by exact_mod_cast hBcard
    nlinarith
  have hTsize : (Fintype.card ι : ℝ) ≤ (d : ℝ) * (T.card : ℝ) := by
    have h1 : (S.card : ℝ) ≤ 2 * (T.card : ℝ) := by exact_mod_cast hTcard
    nlinarith
  have hcorrB : signedAvgCorr D₀ F B ≤ γ := hsda B hBsize hBne
  have hcorrT : signedAvgCorr D₀ F T ≤ γ := hsda T hTsize hTne
  have hmemS : ∀ i ∈ S,
      1 / N < pmfExpect (F i) f - pmfExpect D₀ f ∧
        varPMF (F i) f < N * (pmfExpect (F i) f - pmfExpect D₀ f) ^ 2 := by
    intro i hi
    have hlt := (mem_filter.mp hi).2
    have h1 : 1 / N < pmfExpect (F i) f - pmfExpect D₀ f :=
      lt_of_le_of_lt (le_max_left _ _) hlt
    have h2 : Real.sqrt (varPMF (F i) f / N) < pmfExpect (F i) f - pmfExpect D₀ f :=
      lt_of_le_of_lt (le_max_right _ _) hlt
    have hsq : varPMF (F i) f / N < (pmfExpect (F i) f - pmfExpect D₀ f) ^ 2 := by
      have hnn : 0 ≤ varPMF (F i) f / N := div_nonneg (varPMF_nonneg _ _) hN.le
      calc
        varPMF (F i) f / N = (Real.sqrt (varPMF (F i) f / N)) ^ 2 := (Real.sq_sqrt hnn).symm
        _ < (pmfExpect (F i) f - pmfExpect D₀ f) ^ 2 :=
          sq_lt_sq' (by linarith [Real.sqrt_nonneg (varPMF (F i) f / N), h1,
            one_div_pos.mpr hN]) h2
    exact ⟨h1, by linarith [(div_lt_iff₀ hN).mp hsq]⟩
  -- `1 / N < M` because `B` is nonempty and every element of `B` is in `S`
  have hMgt : 1 / N < M := by
    obtain ⟨i0, hi0⟩ := hBne
    exact lt_of_lt_of_le (hmemS i0 (hBS hi0)).1 (hBmax i0 hi0)
  have hMpos : 0 < M := lt_trans (one_div_pos.mpr hN) hMgt
  set μ₀ := pmfExpect D₀ f
  set σ₀ := varPMF D₀ f
  have hσ₀_nn : 0 ≤ σ₀ := varPMF_nonneg D₀ f
  have hμ₀_Icc := pmfExpect_mem_Icc D₀ f
  -- Step 1: Bound `U_B := (1/|B|) ∑_{i ∈ B} E_{F i}[(f - μ₀)^2] < (N + 1) M^2`
  set g2 : X → ℝ := fun x => (f x - μ₀) ^ 2
  have hUB_lt : (∑ i ∈ B, pmfExpect (F i) g2) / (B.card : ℝ) < (N + 1) * M ^ 2 := by
    have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hBne.card_pos
    rw [div_lt_iff₀ hBpos]
    have hsum_lt : ∑ i ∈ B, pmfExpect (F i) g2 < ∑ _i ∈ B, (N + 1) * M ^ 2 := by
      refine sum_lt_sum_of_nonempty hBne fun i hi => ?_
      have ⟨h1, h2⟩ := hmemS i (hBS hi)
      have hleM : pmfExpect (F i) f - μ₀ ≤ M := hBmax i hi
      have hpos_d : 0 < pmfExpect (F i) f - μ₀ := lt_trans (one_div_pos.mpr hN) h1
      have hsq_le : (pmfExpect (F i) f - μ₀) ^ 2 ≤ M ^ 2 := by nlinarith
      rw [pmfExpect_sub_sq]
      nlinarith
    simpa [sum_const, nsmul_eq_mul, mul_comm] using hsum_lt
  -- Step 2: Compare `σ₀` and `U_B` using Cauchy-Schwarz on `g2`
  have hg2_norm : innerD0 D₀ g2 g2 ≤ σ₀ := by
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have habs : |f x - μ₀| ≤ 1 := abs_le.mpr ⟨by linarith [f.nonneg x, hμ₀_Icc.2],
      by linarith [f.le_one x, hμ₀_Icc.1]⟩
    have hsq1 : (f x - μ₀) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (f x - μ₀)]
    nlinarith [sq_nonneg (f x - μ₀)]
  have hdiff_sq :
      ((∑ i ∈ B, pmfExpect (F i) g2) / (B.card : ℝ) - σ₀) ^ 2 ≤ σ₀ * γ := by
    have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hBne.card_pos
    have heq :
        (∑ i ∈ B, pmfExpect (F i) g2) / (B.card : ℝ) - σ₀ =
          (∑ i ∈ B, (pmfExpect (F i) g2 - pmfExpect D₀ g2)) / (B.card : ℝ) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div,
        mul_div_cancel_left₀ _ hBpos.ne']
      rfl
    rw [heq]
    have hcs := avg_pmfExpect_sub_sq_le hD₀ F hBne g2
    calc
      ((∑ i ∈ B, (pmfExpect (F i) g2 - pmfExpect D₀ g2)) / (B.card : ℝ)) ^ 2
          ≤ innerD0 D₀ g2 g2 * signedAvgCorr D₀ F B := hcs
      _ ≤ σ₀ * γ := mul_le_mul hg2_norm hcorrB
          (by rw [signedAvgCorr_eq_expect_sq D₀ F hBne]; exact sum_nonneg fun _ _ => by positivity)
          hσ₀_nn
  have hσ₀_le : σ₀ < 2 * (N + 1) * M ^ 2 + γ := by
    set UB := (∑ i ∈ B, pmfExpect (F i) g2) / (B.card : ℝ)
    have hamgm : (σ₀ - UB) ^ 2 ≤ σ₀ * γ := by
      rw [← neg_sub, neg_sq]; exact hdiff_sq
    have hlin : σ₀ - UB ≤ (σ₀ + γ) / 2 := by
      by_cases hsign : σ₀ - UB ≤ 0
      · linarith
      · have hpos' : 0 ≤ σ₀ - UB := le_of_not_ge hsign
        nlinarith [sq_nonneg ((σ₀ - γ) / 2)]
    linarith
  -- Step 3: Lower bound `σ₀ * γ` using `T`
  set g1 : X → ℝ := fun x => f x - μ₀
  have hM_le_T : M ≤ (∑ i ∈ T, (pmfExpect (F i) g1 - pmfExpect D₀ g1)) / (T.card : ℝ) := by
    have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hTne.card_pos
    rw [le_div_iff₀ hTpos]
    have hsum : ∑ _i ∈ T, M ≤ ∑ i ∈ T, (pmfExpect (F i) g1 - pmfExpect D₀ g1) := by
      refine sum_le_sum fun i hi => ?_
      have h1 : pmfExpect (F i) g1 = pmfExpect (F i) f - μ₀ := by
        simp only [g1, pmfExpect, mul_sub, sum_sub_distrib, ← sum_mul,
          Cslib.Probability.PMF.sum_toReal, one_mul]
      have h0 : pmfExpect D₀ g1 = 0 := by
        simp only [g1, pmfExpect, mul_sub, sum_sub_distrib, ← sum_mul,
          Cslib.Probability.PMF.sum_toReal, one_mul]
        exact sub_self μ₀
      rw [h1, h0, sub_zero]
      exact hTmin i hi
    simpa [sum_const, nsmul_eq_mul, mul_comm] using hsum
  have hM_sq_le : M ^ 2 ≤ σ₀ * γ := by
    have hcs := avg_pmfExpect_sub_sq_le hD₀ F hTne g1
    have hg1_norm : innerD0 D₀ g1 g1 = σ₀ := by
      simp only [innerD0, g1, σ₀, μ₀, varPMF, sq]
    rw [hg1_norm] at hcs
    calc
      M ^ 2 ≤ ((∑ i ∈ T, (pmfExpect (F i) g1 - pmfExpect D₀ g1)) / (T.card : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hMpos.le hM_le_T 2
      _ ≤ σ₀ * signedAvgCorr D₀ F T := hcs
      _ ≤ σ₀ * γ := mul_le_mul_of_nonneg_left hcorrT hσ₀_nn
  -- Step 4: Combine Steps 2 and 3 to obtain `M^2 < (2 (N + 1) γ + (N γ)^2) M^2 ≤ M^2`
  have h1_lt_NM : 1 < N * M := by
    have := (div_lt_iff₀ hN).mp hMgt
    linarith
  have hγsq : γ ^ 2 ≤ (N * γ) ^ 2 * M ^ 2 := by
    have : γ ^ 2 * 1 ≤ γ ^ 2 * (N * M) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg γ)
    nlinarith
  rcases hγ.eq_or_lt with rfl | hγpos
  · rw [mul_zero] at hM_sq_le
    nlinarith
  · have hstrict : σ₀ * γ < (2 * (N + 1) * M ^ 2 + γ) * γ :=
      mul_lt_mul_of_pos_right hσ₀_le hγpos
    nlinarith [mul_le_mul_of_nonneg_right hcond (sq_nonneg M)]

/-- Flip a `[0, 1]`-valued query `f` to `1 - f`. -/
private def VStatQuery.flip (f : VStatQuery X) : VStatQuery X where
  toFun x := 1 - f x
  mem_Icc' x := ⟨by linarith [f.le_one x], by linarith [f.nonneg x]⟩

private theorem pmfExpect_flip (D : PMF X) (f : VStatQuery X) :
    pmfExpect D f.flip = 1 - pmfExpect D f := by
  simp only [pmfExpect, VStatQuery.flip, mul_sub, mul_one, sum_sub_distrib,
    Cslib.Probability.PMF.sum_toReal]

private theorem varPMF_flip (D : PMF X) (f : VStatQuery X) :
    varPMF D f.flip = varPMF D f := by
  simp only [varPMF, pmfExpect_flip]
  refine sum_congr rfl fun x _ => ?_
  change (D x).toReal * ((1 - f x) - (1 - pmfExpect D f)) ^ 2 = _
  ring

/-- Single-query two-sided bad-set bound for variance-based `VSTAT(N)`: at most `4 m / d`
distributions in `F` reject `pmfExpect D₀ f`. -/
theorem card_vstat_bad_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {D₀ : PMF X} (hD₀ : ∀ x, D₀ x ≠ 0) (F : ι → PMF X) {γ N : ℝ} {d : ℕ}
    (hγ : 0 ≤ γ) (hN : 0 < N) (hcond : 2 * (N + 1) * γ + (N * γ) ^ 2 ≤ 1)
    (hsda : HasSignedSDA D₀ F γ d) (f : VStatQuery X) :
    ((@Finset.filter ι (fun i => ¬ vstatValid (F i) N f (pmfExpect D₀ f))
        (Classical.decPred _) univ).card : ℝ) * (d : ℝ) ≤ 4 * (Fintype.card ι : ℝ) := by
  classical
  set Spos := (univ : Finset ι).filter fun i =>
    max (1 / N) (Real.sqrt (varPMF (F i) f / N)) < pmfExpect (F i) f - pmfExpect D₀ f
  set Sneg := (univ : Finset ι).filter fun i =>
    max (1 / N) (Real.sqrt (varPMF (F i) f.flip / N)) <
      pmfExpect (F i) f.flip - pmfExpect D₀ f.flip
  have hcov : (@Finset.filter ι (fun i => ¬ vstatValid (F i) N f (pmfExpect D₀ f))
        (Classical.decPred _) univ) ⊆ Spos ∪ Sneg := by
    intro i hi
    have hnot := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hi |>.2
    unfold vstatValid at hnot
    push Not at hnot
    rw [mem_union]
    rcases lt_abs.mp hnot with h1 | h2
    · right
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [varPMF_flip, pmfExpect_flip, pmfExpect_flip]
      linarith
    · left
      rw [mem_filter]
      exact ⟨mem_univ _, by linarith⟩
  have hcard_le :
      ((@Finset.filter ι (fun i => ¬ vstatValid (F i) N f (pmfExpect D₀ f))
          (Classical.decPred _) univ).card : ℝ) ≤ (Spos.card : ℝ) + (Sneg.card : ℝ) := by
    exact_mod_cast (card_le_card hcov).trans (card_union_le Spos Sneg)
  have hpos := card_vstat_bad_pos_le hD₀ F hγ hN hcond hsda f
  have hneg := card_vstat_bad_pos_le hD₀ F hγ hN hcond hsda f.flip
  have hmul := mul_le_mul_of_nonneg_right hcard_le (Nat.cast_nonneg (α := ℝ) d)
  linarith

/-- Single-query bad-set bound for Bernoulli-variance `VSTAT(N)`: at most `2 m / d` distributions
in `F` reject `pmfExpect D₀ f` whenever `2 N γ ≤ 1`. -/
theorem card_vstatBernoulli_bad_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {D₀ : PMF X} (hD₀ : ∀ x, D₀ x ≠ 0) (F : ι → PMF X) {γ N : ℝ} {d : ℕ}
    (hN : 0 < N) (hcond : 2 * N * γ ≤ 1)
    (hsda : HasSignedSDA D₀ F γ d) (f : VStatQuery X) :
    ((@Finset.filter ι (fun i => ¬ vstatBernoulliValid (F i) N f (pmfExpect D₀ f))
        (Classical.decPred _) univ).card : ℝ) * (d : ℝ) ≤ 2 * (Fintype.card ι : ℝ) := by
  classical
  have hside (g : VStatQuery X) :
      (((univ : Finset ι).filter fun i =>
          max (1 / N) (Real.sqrt (pmfExpect (F i) g * (1 - pmfExpect (F i) g) / N)) <
            pmfExpect (F i) g - pmfExpect D₀ g).card : ℝ) * (d : ℝ) ≤
        (Fintype.card ι : ℝ) := by
    set S := (univ : Finset ι).filter fun i =>
      max (1 / N) (Real.sqrt (pmfExpect (F i) g * (1 - pmfExpect (F i) g) / N)) <
        pmfExpect (F i) g - pmfExpect D₀ g
    by_contra hgt
    push Not at hgt
    have hcardpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hSne : S.Nonempty := by
      refine Finset.card_pos.mp ?_
      by_contra h0
      have hS0 : S.card = 0 := by omega
      rw [hS0, Nat.cast_zero, zero_mul] at hgt
      linarith
    have hSsize : (Fintype.card ι : ℝ) ≤ (d : ℝ) * (S.card : ℝ) := by linarith
    have hcorr : signedAvgCorr D₀ F S ≤ γ := hsda S hSsize hSne
    set μ₀ := pmfExpect D₀ g
    have hμ₀ := pmfExpect_mem_Icc D₀ g
    have hμ₀_prod_nn : 0 ≤ μ₀ * (1 - μ₀) := mul_nonneg hμ₀.1 (sub_nonneg.mpr hμ₀.2)
    have hpt : ∀ i ∈ S,
        Real.sqrt (μ₀ * (1 - μ₀) / (2 * N)) < pmfExpect (F i) g - μ₀ := by
      intro i hi
      have hlt := (mem_filter.mp hi).2
      have h1 : 1 / N < pmfExpect (F i) g - μ₀ := lt_of_le_of_lt (le_max_left _ _) hlt
      have h2 : Real.sqrt (pmfExpect (F i) g * (1 - pmfExpect (F i) g) / N) <
          pmfExpect (F i) g - μ₀ := lt_of_le_of_lt (le_max_right _ _) hlt
      have hμi := pmfExpect_mem_Icc (F i) g
      have hdiff_pos : 0 < pmfExpect (F i) g - μ₀ := lt_trans (one_div_pos.mpr hN) h1
      have hsq : pmfExpect (F i) g * (1 - pmfExpect (F i) g) / N <
          (pmfExpect (F i) g - μ₀) ^ 2 := by
        have hnn : 0 ≤ pmfExpect (F i) g * (1 - pmfExpect (F i) g) / N :=
          div_nonneg (mul_nonneg hμi.1 (sub_nonneg.mpr hμi.2)) hN.le
        have hsqrt_nn : 0 ≤ Real.sqrt (pmfExpect (F i) g * (1 - pmfExpect (F i) g) / N) :=
          Real.sqrt_nonneg _
        calc
          pmfExpect (F i) g * (1 - pmfExpect (F i) g) / N
              = (Real.sqrt (pmfExpect (F i) g * (1 - pmfExpect (F i) g) / N)) ^ 2 :=
                (Real.sq_sqrt hnn).symm
          _ < (pmfExpect (F i) g - μ₀) ^ 2 := sq_lt_sq' (by linarith) h2
      have hvar_diff : μ₀ * (1 - μ₀) - pmfExpect (F i) g * (1 - pmfExpect (F i) g) ≤
          pmfExpect (F i) g - μ₀ := by
        have hid : μ₀ * (1 - μ₀) - pmfExpect (F i) g * (1 - pmfExpect (F i) g) =
            (pmfExpect (F i) g - μ₀) * (pmfExpect (F i) g + μ₀ - 1) := by ring
        rw [hid]
        nlinarith [hμi.2, hμ₀.2]
      have hdiv_lt : μ₀ * (1 - μ₀) / (2 * N) < (pmfExpect (F i) g - μ₀) ^ 2 := by
        have hA : μ₀ * (1 - μ₀) / N < 2 * (pmfExpect (F i) g - μ₀) ^ 2 := by
          have h1' : (pmfExpect (F i) g - μ₀) / N < (pmfExpect (F i) g - μ₀) ^ 2 := by
            rw [div_lt_iff₀ hN]
            have := (div_lt_iff₀ hN).mp h1
            nlinarith
          have hB : μ₀ * (1 - μ₀) / N - pmfExpect (F i) g * (1 - pmfExpect (F i) g) / N ≤
              (pmfExpect (F i) g - μ₀) / N := by
            rw [← sub_div]
            exact div_le_div_of_nonneg_right hvar_diff hN.le
          linarith
        linarith [show μ₀ * (1 - μ₀) / (2 * N) = (μ₀ * (1 - μ₀) / N) / 2 by ring]
      calc
        Real.sqrt (μ₀ * (1 - μ₀) / (2 * N))
            < Real.sqrt ((pmfExpect (F i) g - μ₀) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hdiv_lt
        _ = pmfExpect (F i) g - μ₀ := Real.sqrt_sq hdiff_pos.le
    have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
    have havg_gt :
        Real.sqrt (μ₀ * (1 - μ₀) / (2 * N)) <
          (∑ i ∈ S, (pmfExpect (F i) g - μ₀)) / (S.card : ℝ) := by
      rw [lt_div_iff₀ hSpos]
      have hsum := sum_lt_sum_of_nonempty hSne hpt
      simpa [sum_const, nsmul_eq_mul, mul_comm] using hsum
    have hcs := avg_pmfExpect_sub_sq_le hD₀ F hSne (fun x => g x - μ₀)
    have hnorm : innerD0 D₀ (fun x => g x - μ₀) (fun x => g x - μ₀) ≤ μ₀ * (1 - μ₀) := by
      have : innerD0 D₀ (fun x => g x - μ₀) (fun x => g x - μ₀) = varPMF D₀ g := by
        simp only [innerD0, μ₀, varPMF, sq]
      rw [this]
      exact varPMF_le_mul_one_sub D₀ g
    have heq_avg :
        (∑ i ∈ S, (pmfExpect (F i) (fun x => g x - μ₀) - pmfExpect D₀ (fun x => g x - μ₀))) /
            (S.card : ℝ) =
          (∑ i ∈ S, (pmfExpect (F i) g - μ₀)) / (S.card : ℝ) := by
      congr 1
      refine sum_congr rfl fun i _ => ?_
      have h1 : pmfExpect (F i) (fun x => g x - μ₀) = pmfExpect (F i) g - μ₀ := by
        simp only [pmfExpect, mul_sub, sum_sub_distrib, ← sum_mul,
          Cslib.Probability.PMF.sum_toReal, one_mul]
      have h0 : pmfExpect D₀ (fun x => g x - μ₀) = 0 := by
        simp only [pmfExpect, mul_sub, sum_sub_distrib, ← sum_mul,
          Cslib.Probability.PMF.sum_toReal, one_mul]
        exact sub_self μ₀
      rw [h1, h0, sub_zero]
    rw [heq_avg] at hcs
    have hsq_lt :
        μ₀ * (1 - μ₀) / (2 * N) <
          ((∑ i ∈ S, (pmfExpect (F i) g - μ₀)) / (S.card : ℝ)) ^ 2 := by
      calc
        μ₀ * (1 - μ₀) / (2 * N) = (Real.sqrt (μ₀ * (1 - μ₀) / (2 * N))) ^ 2 :=
          (Real.sq_sqrt (by positivity)).symm
        _ < ((∑ i ∈ S, (pmfExpect (F i) g - μ₀)) / (S.card : ℝ)) ^ 2 :=
          sq_lt_sq' (by linarith [Real.sqrt_nonneg (μ₀ * (1 - μ₀) / (2 * N))]) havg_gt
    have hupper :
        ((∑ i ∈ S, (pmfExpect (F i) g - μ₀)) / (S.card : ℝ)) ^ 2 ≤ μ₀ * (1 - μ₀) * γ :=
      hcs.trans (mul_le_mul hnorm hcorr
        (by rw [signedAvgCorr_eq_expect_sq D₀ F hSne]; exact sum_nonneg fun _ _ => by positivity)
        hμ₀_prod_nn)
    have hlt_prod : μ₀ * (1 - μ₀) / (2 * N) < μ₀ * (1 - μ₀) * γ := lt_of_lt_of_le hsq_lt hupper
    have hdiv_le : μ₀ * (1 - μ₀) * γ ≤ μ₀ * (1 - μ₀) / (2 * N) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  set Spos := (univ : Finset ι).filter fun i =>
    max (1 / N) (Real.sqrt (pmfExpect (F i) f * (1 - pmfExpect (F i) f) / N)) <
      pmfExpect (F i) f - pmfExpect D₀ f
  set Sneg := (univ : Finset ι).filter fun i =>
    max (1 / N) (Real.sqrt (pmfExpect (F i) f.flip * (1 - pmfExpect (F i) f.flip) / N)) <
      pmfExpect (F i) f.flip - pmfExpect D₀ f.flip
  have hcov : (@Finset.filter ι (fun i =>
      ¬ vstatBernoulliValid (F i) N f (pmfExpect D₀ f))
        (Classical.decPred _) univ) ⊆ Spos ∪ Sneg := by
    intro i hi
    have hnot := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hi |>.2
    unfold vstatBernoulliValid vstatTol at hnot
    change ¬ |pmfExpect D₀ f - pmfExpect (F i) f| ≤
      max (1 / N) (Real.sqrt (pmfExpect (F i) f * (1 - pmfExpect (F i) f) / N)) at hnot
    push Not at hnot
    rw [mem_union]
    rcases lt_abs.mp hnot with h1 | h2
    · right
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [pmfExpect_flip, pmfExpect_flip,
        show (1 - pmfExpect (F i) f) * (1 - (1 - pmfExpect (F i) f)) =
          pmfExpect (F i) f * (1 - pmfExpect (F i) f) by ring]
      linarith
    · left
      rw [mem_filter]
      exact ⟨mem_univ _, by linarith⟩
  have hcard_le :
      ((@Finset.filter ι (fun i =>
          ¬ vstatBernoulliValid (F i) N f (pmfExpect D₀ f)) (Classical.decPred _) univ).card : ℝ) ≤
        (Spos.card : ℝ) + (Sneg.card : ℝ) := by
    exact_mod_cast (card_le_card hcov).trans (card_union_le Spos Sneg)
  have hmul := mul_le_mul_of_nonneg_right hcard_le (Nat.cast_nonneg (α := ℝ) d)
  linarith [hside f, hside f.flip]

omit [Fintype X] in
/-- Structural induction on a `ProbOracleComp`: if for every query `f`, at most `B` oracles
`O i` disagree with `O₀` at `f`, then a `q`-query randomized algorithm's summed acceptance
probability difference over `i : ι` is at most `q * B`. -/
private theorem sum_abs_acceptProbVStat_sub_le {ι : Type*} [Fintype ι]
    (O₀ : VStatQuery X → ℝ) (O : ι → VStatQuery X → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hbad : ∀ f : VStatQuery X,
      (((univ : Finset ι).filter fun i => O i f ≠ O₀ f).card : ℝ) ≤ B)
    {A : VStatAlgorithm X} {q : ℕ} (hq : A.IsQueryBounded q) :
    ∑ i : ι, |acceptProbVStat (O i) A - acceptProbVStat O₀ A| ≤ (q : ℝ) * B := by
  classical
  induction hq with
  | pure b n =>
    have hzero : ∀ i : ι, acceptProbVStat (O i) (pure b) = acceptProbVStat O₀ (pure b) := by
      intro i
      simp [acceptProbVStat]
    simp only [hzero, sub_self, abs_zero, sum_const_zero]
    positivity
  | liftBind s cont n hcont ih =>
    cases s with
    | inl m =>
      have hcost : Sum.elim (fun _ : ℕ => 0) (fun _ : VStatQuery X => 1) (Sum.inl m) = 0 := rfl
      rw [hcost, add_zero]
      have heval (ans : VStatQuery X → ℝ) :
          acceptProbVStat ans (OracleComp.query (Sum.inl m) >>= cont) =
            (∑ r : Fin (m + 1), acceptProbVStat ans (cont r)) / (m + 1 : ℝ) := by
        simp only [acceptProbVStat, OracleComp.evalWith_bind, OracleComp.evalWith_query,
          ProbComp.unifOracle, Cslib.Probability.PMF.bind_apply_toReal]
        simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
          ENNReal.toReal_inv, ENNReal.toReal_natCast, ← mul_sum, div_eq_inv_mul]
        simp only [Nat.cast_add, Nat.cast_one]
      have hstep :
          ∑ i : ι, |acceptProbVStat (O i) (OracleComp.query (Sum.inl m) >>= cont) -
              acceptProbVStat O₀ (OracleComp.query (Sum.inl m) >>= cont)| ≤
            (∑ r : Fin (m + 1), ∑ i : ι,
              |acceptProbVStat (O i) (cont r) - acceptProbVStat O₀ (cont r)|) / (m + 1 : ℝ) := by
        have hmpos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
        rw [le_div_iff₀ hmpos, sum_comm]
        calc
          (∑ i : ι, |acceptProbVStat (O i) (OracleComp.query (Sum.inl m) >>= cont) -
              acceptProbVStat O₀ (OracleComp.query (Sum.inl m) >>= cont)|) * (m + 1 : ℝ)
              = ∑ i : ι, |∑ r : Fin (m + 1),
                  (acceptProbVStat (O i) (cont r) - acceptProbVStat O₀ (cont r))| := by
                rw [sum_mul]
                refine sum_congr rfl fun i _ => ?_
                rw [heval, heval, ← sub_div, ← sum_sub_distrib, abs_div,
                  abs_of_pos hmpos, div_mul_cancel₀ _ hmpos.ne']
          _ ≤ ∑ i : ι, ∑ r : Fin (m + 1),
                |acceptProbVStat (O i) (cont r) - acceptProbVStat O₀ (cont r)| :=
                sum_le_sum fun i _ => abs_sum_le_sum_abs _ _
      calc
        ∑ i : ι, |acceptProbVStat (O i) (OracleComp.query (Sum.inl m) >>= cont) -
            acceptProbVStat O₀ (OracleComp.query (Sum.inl m) >>= cont)|
            ≤ (∑ r : Fin (m + 1), ∑ i : ι,
                |acceptProbVStat (O i) (cont r) - acceptProbVStat O₀ (cont r)|) / (m + 1 : ℝ) :=
              hstep
        _ ≤ (∑ _r : Fin (m + 1), (n : ℝ) * B) / (m + 1 : ℝ) := by
              gcongr with r
              exact ih r
        _ = (n : ℝ) * B := by
              rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
                Nat.cast_one, mul_div_cancel_left₀ _ (by positivity)]
    | inr f =>
      have hcost : Sum.elim (fun _ : ℕ => 0) (fun _ : VStatQuery X => 1) (Sum.inr f) = 1 := rfl
      rw [hcost, Nat.cast_add, Nat.cast_one]
      have heval (ans : VStatQuery X → ℝ) :
          acceptProbVStat ans (OracleComp.query (Sum.inr f) >>= cont) =
            acceptProbVStat ans (cont (ans f)) := by
        simp [acceptProbVStat, OracleComp.evalWith_bind, OracleComp.evalWith_query, PMF.pure_bind]
      have hprob_Icc (ans : VStatQuery X → ℝ) (P : VStatAlgorithm X) :
          0 ≤ acceptProbVStat ans P ∧ acceptProbVStat ans P ≤ 1 := by
        refine ⟨ENNReal.toReal_nonneg, ?_⟩
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
      have hsplit :
          ∑ i : ι, |acceptProbVStat (O i) (OracleComp.query (Sum.inr f) >>= cont) -
              acceptProbVStat O₀ (OracleComp.query (Sum.inr f) >>= cont)| ≤
            ∑ i : ι, (if O i f ≠ O₀ f then (1 : ℝ)
              else |acceptProbVStat (O i) (cont (O₀ f)) - acceptProbVStat O₀ (cont (O₀ f))|) := by
        refine sum_le_sum fun i _ => ?_
        rw [heval, heval]
        by_cases hne : O i f ≠ O₀ f
        · rw [ite_eq_left hne]
          have h1 := hprob_Icc (O i) (cont (O i f))
          have h2 := hprob_Icc O₀ (cont (O₀ f))
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · rw [ite_eq_right hne, not_not.mp hne]
      have hgood_le :
          ∑ i : ι, (if O i f ≠ O₀ f then (0 : ℝ)
              else |acceptProbVStat (O i) (cont (O₀ f)) - acceptProbVStat O₀ (cont (O₀ f))|) ≤
            (n : ℝ) * B := by
        calc
          ∑ i : ι, (if O i f ≠ O₀ f then (0 : ℝ)
                else |acceptProbVStat (O i) (cont (O₀ f)) - acceptProbVStat O₀ (cont (O₀ f))|)
              ≤ ∑ i : ι, |acceptProbVStat (O i) (cont (O₀ f)) -
                  acceptProbVStat O₀ (cont (O₀ f))| := by
                refine sum_le_sum fun i _ => ?_
                split_ifs
                · exact abs_nonneg _
                · exact le_rfl
          _ ≤ (n : ℝ) * B := ih (O₀ f)
      have hbad_sum :
          ∑ i : ι, (if O i f ≠ O₀ f then (1 : ℝ) else 0) =
            (((univ : Finset ι).filter fun i => O i f ≠ O₀ f).card : ℝ) := by
        rw [Finset.sum_boole]
      have hdecomp :
          ∑ i : ι, (if O i f ≠ O₀ f then (1 : ℝ)
              else |acceptProbVStat (O i) (cont (O₀ f)) - acceptProbVStat O₀ (cont (O₀ f))|) =
            ∑ i : ι, (if O i f ≠ O₀ f then (1 : ℝ) else 0) +
              ∑ i : ι, (if O i f ≠ O₀ f then (0 : ℝ)
                else |acceptProbVStat (O i) (cont (O₀ f)) -
                  acceptProbVStat O₀ (cont (O₀ f))|) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      calc
        ∑ i : ι, |acceptProbVStat (O i) (OracleComp.query (Sum.inr f) >>= cont) -
            acceptProbVStat O₀ (OracleComp.query (Sum.inr f) >>= cont)|
            ≤ ∑ i : ι, (if O i f ≠ O₀ f then (1 : ℝ) else 0) +
                ∑ i : ι, (if O i f ≠ O₀ f then (0 : ℝ)
                  else |acceptProbVStat (O i) (cont (O₀ f)) -
                    acceptProbVStat O₀ (cont (O₀ f))|) := hsplit.trans_eq hdecomp
        _ ≤ B + (n : ℝ) * B := add_le_add (hbad_sum ▸ hbad f) hgood_le
        _ = ((n : ℝ) + 1) * B := by ring

/-- Shared reference-oracle query lower bound: answer each query with `pmfExpect D₀ f` whenever
that reference mean is valid under `F i`, and otherwise with `pmfExpect (F i) f`. Any `q`-query
algorithm distinguishing `F` from `D₀` with success probability at least `2 / 3` satisfies
`(d : ℝ) ≤ 3 * c * (q : ℝ)` whenever the per-query bad set has size at most `c * |ι| / d`. -/
private theorem sq_lower_bound_of_ref_oracle {ι : Type*} [Fintype ι] [Nonempty ι]
    {D₀ : PMF X} (F : ι → PMF X) {d q : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (valid : PMF X → VStatQuery X → ℝ → Prop)
    (hexact : ∀ D f, valid D f (pmfExpect D f))
    (hbad_card : ∀ f : VStatQuery X,
      (@Finset.filter ι (fun i => ¬ valid (F i) f (pmfExpect D₀ f))
        (Classical.decPred _) univ).card * (d : ℝ) ≤ c * (Fintype.card ι : ℝ))
    {A : VStatAlgorithm X}
    (hdist : (∀ answer : VStatQuery X → ℝ, (∀ f, valid D₀ f (answer f)) →
        acceptProbVStat answer A ≤ 1 / 3) ∧
      (∀ i : ι, ∀ answer : VStatQuery X → ℝ, (∀ f, valid (F i) f (answer f)) →
        2 / 3 ≤ acceptProbVStat answer A))
    (hq : A.IsQueryBounded q) :
    (d : ℝ) ≤ 3 * c * (q : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · simp only [Nat.cast_zero]
    positivity
  have hdposR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hdpos
  have hmposR : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let O₀ : VStatQuery X → ℝ := fun f => pmfExpect D₀ f
  let O : ι → VStatQuery X → ℝ := fun i f =>
    if valid (F i) f (O₀ f) then O₀ f else pmfExpect (F i) f
  have hO₀_valid : ∀ f, valid D₀ f (O₀ f) := hexact D₀
  have hO_valid : ∀ i f, valid (F i) f (O i f) := by
    intro i f
    dsimp only [O]
    split_ifs with h
    · exact h
    · exact hexact (F i) f
  have hbad : ∀ f : VStatQuery X,
      (((univ : Finset ι).filter fun i => O i f ≠ O₀ f).card : ℝ) ≤
        c * (Fintype.card ι : ℝ) / (d : ℝ) := by
    intro f
    have hsub : ((univ : Finset ι).filter fun i => O i f ≠ O₀ f) ⊆
        @Finset.filter ι (fun i => ¬ valid (F i) f (O₀ f)) (Classical.decPred _) univ := by
      intro i hi
      rw [mem_filter] at hi
      exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨mem_univ _, fun hv => hi.2 (by simp [O, hv])⟩
    have h1 : (((univ : Finset ι).filter fun i => O i f ≠ O₀ f).card : ℝ) ≤
        ((@Finset.filter ι (fun i => ¬ valid (F i) f (O₀ f))
          (Classical.decPred _) univ).card : ℝ) := by
      exact_mod_cast card_le_card hsub
    rw [le_div_iff₀ hdposR]
    exact (mul_le_mul_of_nonneg_right h1 hdposR.le).trans (hbad_card f)
  have hsum_le := sum_abs_acceptProbVStat_sub_le O₀ O (by positivity) hbad hq
  have hnull : acceptProbVStat O₀ A ≤ 1 / 3 := hdist.1 O₀ hO₀_valid
  have halt : ∀ i : ι, 2 / 3 ≤ acceptProbVStat (O i) A := fun i => hdist.2 i (O i) (hO_valid i)
  have hsum_ge : (Fintype.card ι : ℝ) * (1 / 3) ≤
      ∑ i : ι, |acceptProbVStat (O i) A - acceptProbVStat O₀ A| := by
    calc
      (Fintype.card ι : ℝ) * (1 / 3) = ∑ _i : ι, (1 / 3 : ℝ) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ ∑ i : ι, |acceptProbVStat (O i) A - acceptProbVStat O₀ A| := by
        refine sum_le_sum fun i _ => ?_
        exact le_trans (by linarith [halt i, hnull]) (le_abs_self _)
  have hcomb : (Fintype.card ι : ℝ) * (1 / 3) ≤
      (q : ℝ) * (c * (Fintype.card ι : ℝ) / (d : ℝ)) := hsum_ge.trans hsum_le
  have hmul : (Fintype.card ι : ℝ) * (d : ℝ) ≤ 3 * c * (q : ℝ) * (Fintype.card ι : ℝ) := by
    have h' := (le_div_iff₀ hdposR).mp (by
      calc
        (Fintype.card ι : ℝ) * (1 / 3) ≤ (q : ℝ) * (c * (Fintype.card ι : ℝ) / (d : ℝ)) := hcomb
        _ = (c * (q : ℝ) * (Fintype.card ι : ℝ)) / (d : ℝ) := by ring)
    linarith
  nlinarith

/-- Randomized query lower bound for variance-based `VSTAT(N)` from the signed statistical
dimension `signedSda`: if `d ≤ signedSda D₀ F γ` and
$2(N + 1)\bar{\gamma} + (N\bar{\gamma})^2 \le 1$ (for instance $N = 1/(5\bar{\gamma})$
when $0 < \bar{\gamma} \le 1/10$), then any randomized SQ algorithm distinguishing $\mathcal{F}$
from $\mathcal{D}_0$ with success probability at least `2/3` using at most `q` queries to
`VSTAT(N)` must satisfy `(d : ℝ) ≤ 12 * (q : ℝ)`.

Because `signedAvgCorr ≤ absAvgCorr` (and thus `sda ≤ signedSda`), this hypothesis is strictly
weaker than the published absolute-value SDA of Feldman–Grigorescu–Reyzin–Vempala–Xiao (2017,
Definition 3.6); see `sq_vstat_lower_bound_of_sda` for the corollary under `sda`. -/
theorem sq_vstat_lower_bound_of_signedSda {ι : Type*} [Fintype ι] [Nonempty ι]
    {D₀ : PMF X} (hD₀ : ∀ x, D₀ x ≠ 0) (F : ι → PMF X) {γ N : ℝ} {d q : ℕ}
    (hγ : 0 ≤ γ) (hN : 0 < N) (hcond : 2 * (N + 1) * γ + (N * γ) ^ 2 ≤ 1)
    (hsda : d ≤ signedSda D₀ F γ) {A : VStatAlgorithm X}
    (hdist : DistinguishesVStat A D₀ F N) (hq : A.IsQueryBounded q) :
    (d : ℝ) ≤ 12 * (q : ℝ) := by
  have h := sq_lower_bound_of_ref_oracle F (by norm_num : (0 : ℝ) ≤ 4)
    (fun D f v => vstatValid D N f v)
    (fun D => vstatValid_pmfExpect D hN.le)
    (fun f => card_vstat_bad_le hD₀ F hγ hN hcond (hasSignedSDA_of_le_signedSda hsda) f)
    hdist hq
  linarith

/-- Randomized query lower bound for variance-based `VSTAT(N)` from the published
absolute-value statistical dimension `sda` (corollary of `sq_vstat_lower_bound_of_signedSda`
via `sda_le_signedSda`). -/
theorem sq_vstat_lower_bound_of_sda {ι : Type*} [Fintype ι] [Nonempty ι]
    {D₀ : PMF X} (hD₀ : ∀ x, D₀ x ≠ 0) (F : ι → PMF X) {γ N : ℝ} {d q : ℕ}
    (hγ : 0 ≤ γ) (hN : 0 < N) (hcond : 2 * (N + 1) * γ + (N * γ) ^ 2 ≤ 1)
    (hsda : d ≤ sda D₀ F γ) {A : VStatAlgorithm X}
    (hdist : DistinguishesVStat A D₀ F N) (hq : A.IsQueryBounded q) :
    (d : ℝ) ≤ 12 * (q : ℝ) :=
  sq_vstat_lower_bound_of_signedSda hD₀ F hγ hN hcond
    (hsda.trans (sda_le_signedSda D₀ F γ)) hdist hq

/-- Convenient parameter specialization of `sq_vstat_lower_bound_of_signedSda`: when
`0 < γ ≤ 1 / 10` and `N = 1 / (5 * γ)`, any `q`-query randomized `VSTAT(N)` distinguisher
satisfies `(d : ℝ) ≤ 12 * (q : ℝ)`. -/
theorem sq_vstat_lower_bound_of_signedSda_fifth {ι : Type*} [Fintype ι] [Nonempty ι]
    {D₀ : PMF X} (hD₀ : ∀ x, D₀ x ≠ 0) (F : ι → PMF X) {γ : ℝ} {d q : ℕ}
    (hγpos : 0 < γ) (hγle : γ ≤ 1 / 10) (hsda : d ≤ signedSda D₀ F γ) {A : VStatAlgorithm X}
    (hdist : DistinguishesVStat A D₀ F (1 / (5 * γ))) (hq : A.IsQueryBounded q) :
    (d : ℝ) ≤ 12 * (q : ℝ) := by
  have hN : 0 < 1 / (5 * γ) := by positivity
  have hcond : 2 * (1 / (5 * γ) + 1) * γ + (1 / (5 * γ) * γ) ^ 2 ≤ 1 := by
    have hmul : 1 / (5 * γ) * γ = 1 / 5 := by field_simp [hγpos.ne']
    rw [hmul]
    have h1 : 2 * (1 / (5 * γ) + 1) * γ = 2 / 5 + 2 * γ := by
      field_simp [hγpos.ne']
    rw [h1]
    linarith
  exact sq_vstat_lower_bound_of_signedSda hD₀ F hγpos.le hN hcond hsda hdist hq

/-- Parameter specialization of `sq_vstat_lower_bound_of_sda` at `N = 1 / (5 * γ)` for
`0 < γ ≤ 1 / 10`. -/
theorem sq_vstat_lower_bound_of_sda_fifth {ι : Type*} [Fintype ι] [Nonempty ι]
    {D₀ : PMF X} (hD₀ : ∀ x, D₀ x ≠ 0) (F : ι → PMF X) {γ : ℝ} {d q : ℕ}
    (hγpos : 0 < γ) (hγle : γ ≤ 1 / 10) (hsda : d ≤ sda D₀ F γ) {A : VStatAlgorithm X}
    (hdist : DistinguishesVStat A D₀ F (1 / (5 * γ))) (hq : A.IsQueryBounded q) :
    (d : ℝ) ≤ 12 * (q : ℝ) :=
  sq_vstat_lower_bound_of_signedSda_fifth hD₀ F hγpos hγle
    (hsda.trans (sda_le_signedSda D₀ F γ)) hdist hq

/-- Companion randomized query lower bound for Bernoulli-variance `VSTAT(N)` from the signed
statistical dimension `signedSda`: if `d ≤ signedSda D₀ F γ` and `2 N γ ≤ 1`, then any
randomized `q`-query distinguisher satisfies `(d : ℝ) ≤ 6 * (q : ℝ)`.

Because `sda ≤ signedSda`, this strictly weakens the SDA hypothesis relative to the
absolute-value corollary `sq_vstatBernoulli_lower_bound_of_sda` (a finite indexed-family adaptation
of Feldman–Grigorescu–Reyzin–Vempala–Xiao 2017, Theorem 3.7). -/
theorem sq_vstatBernoulli_lower_bound_of_signedSda {ι : Type*} [Fintype ι] [Nonempty ι]
    {D₀ : PMF X} (hD₀ : ∀ x, D₀ x ≠ 0) (F : ι → PMF X) {γ N : ℝ} {d q : ℕ}
    (hN : 0 < N) (hcond : 2 * N * γ ≤ 1)
    (hsda : d ≤ signedSda D₀ F γ) {A : VStatAlgorithm X}
    (hdist : DistinguishesVStatBernoulli A D₀ F N) (hq : A.IsQueryBounded q) :
    (d : ℝ) ≤ 6 * (q : ℝ) := by
  have h := sq_lower_bound_of_ref_oracle F (by norm_num : (0 : ℝ) ≤ 2)
    (fun D f v => vstatBernoulliValid D N f v)
    (fun D f => (vstatValid_pmfExpect D hN.le f).toBernoulli hN.le)
    (fun f => card_vstatBernoulli_bad_le hD₀ F hN hcond (hasSignedSDA_of_le_signedSda hsda) f)
    hdist hq
  linarith

/-- Randomized query lower bound for Bernoulli-variance `VSTAT(N)` from the finite indexed-family
absolute-value statistical dimension `sda` (a finite indexed-family adaptation of
Feldman–Grigorescu–Reyzin–Vempala–Xiao 2017, Theorem 3.7, under per-input guarantees, full support,
and `2 N γ ≤ 1`; corollary of `sq_vstatBernoulli_lower_bound_of_signedSda` via
`sda_le_signedSda`). -/
theorem sq_vstatBernoulli_lower_bound_of_sda {ι : Type*} [Fintype ι] [Nonempty ι]
    {D₀ : PMF X} (hD₀ : ∀ x, D₀ x ≠ 0) (F : ι → PMF X) {γ N : ℝ} {d q : ℕ}
    (hN : 0 < N) (hcond : 2 * N * γ ≤ 1)
    (hsda : d ≤ sda D₀ F γ) {A : VStatAlgorithm X}
    (hdist : DistinguishesVStatBernoulli A D₀ F N) (hq : A.IsQueryBounded q) :
    (d : ℝ) ≤ 6 * (q : ℝ) :=
  sq_vstatBernoulli_lower_bound_of_signedSda hD₀ F hN hcond
    (hsda.trans (sda_le_signedSda D₀ F γ)) hdist hq

end FiniteDomain

end Cslib.MachineLearning.StatisticalQuery
