/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Matroid.Greedy
public import CslibFrontier.Algorithms.Lean.Submodular.PipageRounding
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous Greedy `(1 - 1/e)` Submodular Maximization over Matroids

This module formalizes the discretized continuous greedy algorithm and its combination with
deterministic pipage rounding for maximizing a monotone submodular function `f : Finset ι → β`
subject to a matroid constraint ([CalinescuChekuriPalVondrak2011], Section 3).

## Algorithm and scope

Starting from `x₀ = 0`, for `N ≥ 1` steps of size `δ = 1 / N`:
1. At step `k < N`, compute the exact multilinear gradient `w_k i = multilinearPartial f x_k i` and
   select a maximum-weight independent set `I_k` of `M` over `xs` via
   `Cslib.Algorithms.Lean.Matroid.greedyMaxBasis`.
2. Advance `x_{k+1} = addOn x_k I_k (1 / N)`.
3. After `N` steps, `x_N ∈ matroidPolytope M` is rounded deterministically by `pipageRound f M x_N`
   to an independent set `I` with `multilinearExt f x_N ≤ f I`.

**Scope note:** `continuousGreedy` evaluates the exact multilinear partial derivatives
`multilinearPartial f x_k` directly rather than the Monte Carlo random-sampling estimates of
[CalinescuChekuriPalVondrak2011], and this module makes no query-complexity or running-time claim.

## Main definitions

* `Cslib.Algorithms.Lean.Submodular.continuousGreedyStep`,
  `Cslib.Algorithms.Lean.Submodular.continuousGreedyIter`,
  `Cslib.Algorithms.Lean.Submodular.continuousGreedy`: discretized `N`-step continuous greedy
  returning a fractional point in `matroidPolytope M`.
* `Cslib.Algorithms.Lean.Submodular.continuousGreedyRounded`: continuous greedy composed with
  deterministic pipage rounding (`pipageRound f M (continuousGreedy f indep xs N)`).

## Main results

* `continuousGreedy_mem_matroidPolytope`: `continuousGreedy f indep xs N ∈ matroidPolytope M` for
  every `N ≥ 1`.
* `continuousGreedy_approx_additive`, `continuousGreedy_approx`: over any ordered field `β` (`ℚ`,
  `ℝ`, …), `continuousGreedy` satisfies
  `(1 - (1 - 1/N)^N) * f O - r.choose 2 * B / N ≤ multilinearExt f x_N`, and for any optimal
  independent `O` within `xs`, `(1 - (1 - 1/N)^N - r.choose 2 / N) * f O ≤ multilinearExt f x_N`
  where `r = matroidRk M Finset.univ`.
* `continuousGreedyRounded_indep`, `multilinearExt_le_continuousGreedyRounded`,
  `continuousGreedyRounded_approx`: ordered-field feasibility and approximation guarantees for
  `continuousGreedyRounded`.
* `one_sub_exp_neg_one_sub_mul_le_continuousGreedy`,
  `one_sub_exp_neg_one_sub_mul_le_continuousGreedyRounded`, `exists_continuousGreedyRounded_eps`:
  over `ℝ`, `(1 - Real.exp (-1) - r.choose 2 / N) * f O` and `(1 - Real.exp (-1) - ε) * f O`
  guarantees for `continuousGreedy` and `continuousGreedyRounded`.

## References

* [CalinescuChekuriPalVondrak2011] Gruia Calinescu, Chandra Chekuri, Martin Pál, and Jan Vondrák,
  *Maximizing a Monotone Submodular Function Subject to a Matroid Constraint*, 2011 (Section 3
  continuous greedy algorithm and pipage rounding; exact theorem numbers not verified against
  primary PDF).
-/

public section

open Cslib.Algorithms.Lean.Matroid (greedyMaxBasis greedyMaxBasis_isBasis'
  mem_of_mem_greedyMaxBasis sum_le_greedyMaxBasis_of_indep)

namespace Cslib.Algorithms.Lean.Submodular

/-! ## Discretized continuous greedy algorithm -/

section Algorithm

/-- One step of discretized continuous greedy with step size `δ`: select a maximum-weight
independent set `I` under the exact multilinear gradient `multilinearPartial f x` via
`Matroid.greedyMaxBasis`, and advance `x` along `δ • 1_I`. -/
@[expose] def continuousGreedyStep {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing β] [LinearOrder β]
    (f : Finset ι → β) (indep : Finset ι → Bool) (xs : List ι) (δ : β) (x : ι → β) : ι → β :=
  addOn x (greedyMaxBasis indep (multilinearPartial f x) xs) δ

/-- `k` iterations of `continuousGreedyStep` with step size `δ` starting from `0`. -/
@[expose] def continuousGreedyIter {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing β] [LinearOrder β]
    (f : Finset ι → β) (indep : Finset ι → Bool) (xs : List ι) (δ : β) : ℕ → (ι → β)
  | 0 => 0
  | k + 1 => continuousGreedyStep f indep xs δ (continuousGreedyIter f indep xs δ k)

/-- Discretized `N`-step **continuous greedy** algorithm ([CalinescuChekuriPalVondrak2011],
Section 3.1) with step size `1 / N`, evaluating exact `multilinearPartial` gradients (no
Monte Carlo sampling or running-time/query bound is claimed). -/
@[expose] def continuousGreedy {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [Field β] [LinearOrder β]
    (f : Finset ι → β) (indep : Finset ι → Bool) (xs : List ι) (N : ℕ) : ι → β :=
  continuousGreedyIter f indep xs (1 / (N : β)) N

/-- Continuous greedy followed by deterministic pipage rounding, returning an independent set of
`M`. -/
@[expose] noncomputable def continuousGreedyRounded {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [Field β] [LinearOrder β] [IsStrictOrderedRing β]
    (f : Finset ι → β) (M : Matroid ι) (indep : Finset ι → Bool) (xs : List ι) (N : ℕ) :
    Finset ι :=
  pipageRound f M (continuousGreedy f indep xs N)

end Algorithm

/-! ## Polytope feasibility and algebraic `(1 - (1 - 1/N)^N)` bound -/

section OrderedField

variable {ι β : Type*} [Fintype ι] [DecidableEq ι]
  [Field β] [LinearOrder β] [IsStrictOrderedRing β]

private theorem continuousGreedyIter_invariant (f : Finset ι → β) {M : Matroid ι}
    {indep : Finset ι → Bool} (hM : ∀ S : Finset ι, indep S = true ↔ M.Indep (S : Set ι))
    (xs : List ι) {δ : β} (hδ : 0 ≤ δ) (k : ℕ) :
    (∀ i, 0 ≤ continuousGreedyIter f indep xs δ k i) ∧
      ∀ S : Finset ι,
        ∑ i ∈ S, continuousGreedyIter f indep xs δ k i ≤ (k : β) * δ * (matroidRk M S : β) := by
  induction k with
  | zero =>
    refine ⟨fun _ => le_rfl, fun S => ?_⟩
    simp [continuousGreedyIter]
  | succ k ih =>
    set xk := continuousGreedyIter f indep xs δ k
    set Ik := greedyMaxBasis indep (multilinearPartial f xk) xs
    have hIk : M.Indep (Ik : Set ι) := (greedyMaxBasis_isBasis' hM _ xs).indep
    refine ⟨fun i => ?_, fun S => ?_⟩
    · simp only [continuousGreedyIter, continuousGreedyStep, addOn]
      split_ifs <;> linarith [ih.1 i]
    · simp only [continuousGreedyIter, continuousGreedyStep, addOn]
      have hsplit : ∑ i ∈ S, (if i ∈ Ik then xk i + δ else xk i) =
          (∑ i ∈ S, xk i) + ((S ∩ Ik).card : β) * δ := by
        have hpt : ∀ i : ι, (if i ∈ Ik then xk i + δ else xk i) =
            xk i + (if i ∈ Ik then δ else 0) := fun i => by split_ifs <;> ring
        simp_rw [hpt]
        rw [Finset.sum_add_distrib]
        congr 1
        simp [nsmul_eq_mul]
      rw [hsplit]
      have hcard_cast : ((S ∩ Ik).card : β) ≤ (matroidRk M S : β) := by
        exact_mod_cast card_inter_le_matroidRk_of_indep hIk S
      have hmul : ((S ∩ Ik).card : β) * δ ≤ (matroidRk M S : β) * δ :=
        mul_le_mul_of_nonneg_right hcard_cast hδ
      have hS := ih.2 S
      rw [Nat.cast_add, Nat.cast_one]
      linarith

private theorem continuousGreedyIter_mem_matroidPolytope (f : Finset ι → β) {M : Matroid ι}
    {indep : Finset ι → Bool} (hM : ∀ S : Finset ι, indep S = true ↔ M.Indep (S : Set ι))
    (xs : List ι) {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    continuousGreedyIter f indep xs (1 / (N : β)) k ∈ matroidPolytope M := by
  have hNpos : (0 : β) < (N : β) := Nat.cast_pos.mpr hN
  have hδ : (0 : β) ≤ 1 / (N : β) := div_nonneg zero_le_one hNpos.le
  obtain ⟨h0, hsum⟩ := continuousGreedyIter_invariant f hM xs hδ k
  refine ⟨h0, fun S => (hsum S).trans ?_⟩
  have hcoef : (k : β) * (1 / (N : β)) ≤ 1 := by
    rw [mul_one_div, div_le_one hNpos]
    exact_mod_cast hk
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) hcoef

/-- After `N ≥ 1` steps, `continuousGreedy` produces a point in `matroidPolytope M`. -/
theorem continuousGreedy_mem_matroidPolytope (f : Finset ι → β) {M : Matroid ι}
    {indep : Finset ι → Bool} (hM : ∀ S : Finset ι, indep S = true ↔ M.Indep (S : Set ι))
    (xs : List ι) {N : ℕ} (hN : 0 < N) :
    continuousGreedy f indep xs N ∈ matroidPolytope M :=
  continuousGreedyIter_mem_matroidPolytope f hM xs hN le_rfl

/-- `continuousGreedyRounded` always outputs an independent set of `M` when `N ≥ 1`, over any
ordered field `β`. -/
theorem continuousGreedyRounded_indep (f : Finset ι → β) {M : Matroid ι}
    {indep : Finset ι → Bool} (hM : ∀ S : Finset ι, indep S = true ↔ M.Indep (S : Set ι))
    (xs : List ι) {N : ℕ} (hN : 0 < N) :
    M.Indep ((continuousGreedyRounded f M indep xs N : Finset ι) : Set ι) :=
  pipageRound_indep f (continuousGreedy_mem_matroidPolytope f hM xs hN)

/-- Pipage rounding does not decrease the multilinear objective at the `continuousGreedy` output,
over any ordered field `β`. -/
theorem multilinearExt_le_continuousGreedyRounded {f : Finset ι → β} (hf : IsSubmodular f)
    {M : Matroid ι} {indep : Finset ι → Bool}
    (hM : ∀ S : Finset ι, indep S = true ↔ M.Indep (S : Set ι))
    (xs : List ι) {N : ℕ} (hN : 0 < N) :
    multilinearExt f (continuousGreedy f indep xs N) ≤
      f (continuousGreedyRounded f M indep xs N) :=
  multilinearExt_le_pipageRound hf (continuousGreedy_mem_matroidPolytope f hM xs hN)

/-- **Additive-error algebraic continuous greedy bound** over any ordered field `β`:
for monotone submodular `f` (`0 ≤ f ∅`), any `B ≥ 0` bounding independent singleton gains
`f {i} - f ∅ ≤ B` on elements `i ∈ xs`, any `N ≥ 1`, and any independent `O` covered by `xs`,
`(1 - (1 - 1/N)^N) * f O - r.choose 2 * B / N ≤ multilinearExt f (continuousGreedy f indep xs N)`,
where `r = matroidRk M Finset.univ`. Evaluates exact `multilinearPartial` gradients (no
sampling or running-time/query claim). -/
theorem continuousGreedy_approx_additive {f : Finset ι → β} (hf : IsSubmodular f)
    (hmono : Monotone f) (hf0 : 0 ≤ f ∅) {M : Matroid ι} {indep : Finset ι → Bool}
    (hM : ∀ S : Finset ι, indep S = true ↔ M.Indep (S : Set ι))
    {xs : List ι} {N : ℕ} (hN : 0 < N) {B : β} (hB0 : 0 ≤ B)
    (hB : ∀ i ∈ xs, M.Indep ({i} : Set ι) → f {i} - f ∅ ≤ B)
    {O : Finset ι} (hO : M.Indep (O : Set ι)) (hOxs : (O : Set ι) ⊆ {i | i ∈ xs}) :
    (1 - (1 - 1 / (N : β)) ^ N) * f O -
        (((matroidRk M Finset.univ).choose 2 : ℕ) : β) * B / (N : β) ≤
      multilinearExt f (continuousGreedy f indep xs N) := by
  have hNpos : (0 : β) < (N : β) := Nat.cast_pos.mpr hN
  set δ : β := 1 / (N : β)
  have hδ_nonneg : 0 ≤ δ := div_nonneg zero_le_one hNpos.le
  have h1sub_nonneg : 0 ≤ 1 - δ := Nat.one_sub_one_div_cast_nonneg N
  set E : β := (((matroidRk M Finset.univ).choose 2 : ℕ) : β) * B
  have hE_nonneg : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) hB0
  have hrec : ∀ k ≤ N,
      f O - multilinearExt f (continuousGreedyIter f indep xs δ k) ≤
        (1 - δ) ^ k * (f O - f ∅) + (k : β) * δ ^ 2 * E := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [continuousGreedyIter]
    | succ k ih =>
      intro hkN
      have hk_le : k ≤ N := Nat.le_of_succ_le hkN
      have hxk_mem := continuousGreedyIter_mem_matroidPolytope f hM xs hN hk_le
      set xk := continuousGreedyIter f indep xs δ k
      set Ik := greedyMaxBasis indep (multilinearPartial f xk) xs
      have hIk : M.Indep (Ik : Set ι) := (greedyMaxBasis_isBasis' hM _ xs).indep
      have hxk0 : ∀ i, 0 ≤ xk i := hxk_mem.1
      have hxk1 : ∀ i, xk i ≤ 1 := mem_matroidPolytope_le_one hxk_mem
      have hgrad_nonneg : ∀ i ∈ xs, 0 ≤ multilinearPartial f xk i := fun i _ =>
        multilinearPartial_nonneg hmono hxk0 hxk1 i
      have hmax : ∑ i ∈ O, multilinearPartial f xk i ≤ ∑ i ∈ Ik, multilinearPartial f xk i :=
        sum_le_greedyMaxBasis_of_indep hM (multilinearPartial f xk) xs hgrad_nonneg hO hOxs
      have hsub := sub_multilinearExt_le_sum_partial hf hmono hxk0 hxk1 O
      have hIk_bound : ∀ i ∈ Ik, xk i + δ ≤ 1 := fun i hi => by
        have hinv := (continuousGreedyIter_invariant f hM xs hδ_nonneg k).2 {i}
        simp only [Finset.sum_singleton] at hinv
        have hrk1 : matroidRk M {i} ≤ 1 :=
          (matroidRk_le_card M {i}).trans_eq (Finset.card_singleton i)
        have hxki : xk i ≤ (k : β) * δ := by
          have hrk_cast : (matroidRk M {i} : β) ≤ 1 := by exact_mod_cast hrk1
          exact hinv.trans (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) hδ_nonneg)
            hrk_cast)
        have hkn : ((k + 1 : ℕ) : β) ≤ (N : β) := by exact_mod_cast hkN
        have hstep : ((k : β) + 1) * δ ≤ 1 := by
          dsimp only [δ]
          rw [mul_one_div, div_le_one hNpos]
          simpa [Nat.cast_add, Nat.cast_one] using hkn
        linarith
      have hIk_B : ∀ i ∈ Ik, f {i} - f ∅ ≤ B := fun i hi =>
        hB i (mem_of_mem_greedyMaxBasis hi) (hIk.subset (Set.singleton_subset_iff.mpr hi))
      have hIk_card : Ik.card ≤ matroidRk M Finset.univ := by
        rw [← (indep_iff_matroidRk_eq_card M Ik).mp hIk]
        exact matroidRk_mono M (Finset.subset_univ Ik)
      have hchoose_le : ((Ik.card.choose 2 : ℕ) : β) * B ≤ E := by
        refine mul_le_mul_of_nonneg_right ?_ hB0
        exact_mod_cast Nat.choose_le_choose 2 hIk_card
      have hstep_val := multilinearExt_addOn_sub_ge hf hmono hxk0 hxk1 hδ_nonneg hIk_bound hIk_B
      have hstep_E : δ * (f O - multilinearExt f xk) - δ ^ 2 * E ≤
          multilinearExt f (continuousGreedyIter f indep xs δ (k + 1)) - multilinearExt f xk := by
        have hmul1 : δ * (f O - multilinearExt f xk) ≤ δ * ∑ i ∈ Ik, multilinearPartial f xk i :=
          mul_le_mul_of_nonneg_left (hsub.trans hmax) hδ_nonneg
        have hmul2 : δ ^ 2 * (((Ik.card.choose 2 : ℕ) : β) * B) ≤ δ ^ 2 * E :=
          mul_le_mul_of_nonneg_left hchoose_le (sq_nonneg δ)
        simp only [continuousGreedyIter, continuousGreedyStep]
        linarith
      have hcontr : f O - multilinearExt f (continuousGreedyIter f indep xs δ (k + 1)) ≤
          (1 - δ) * (f O - multilinearExt f xk) + δ ^ 2 * E := by linarith
      have hih := ih hk_le
      have hmul_ih := mul_le_mul_of_nonneg_left hih h1sub_nonneg
      have hdrop : (1 - δ) * ((k : β) * δ ^ 2 * E) ≤ (k : β) * δ ^ 2 * E :=
        mul_le_of_le_one_left (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg δ)) hE_nonneg)
          (by linarith)
      rw [pow_succ', Nat.cast_add, Nat.cast_one]
      linarith
  have hfinal := hrec N le_rfl
  have hpow_nonneg : 0 ≤ (1 - δ) ^ N := pow_nonneg h1sub_nonneg N
  have hdrop0 : (1 - δ) ^ N * (f O - f ∅) ≤ (1 - δ) ^ N * f O :=
    mul_le_mul_of_nonneg_left (sub_le_self (f O) hf0) hpow_nonneg
  have hNE : (N : β) * δ ^ 2 * E = E / (N : β) := by
    have hNne : (N : β) ≠ 0 := hNpos.ne'
    simp only [δ]
    field_simp [hNne]
  rw [continuousGreedy]
  linarith

/-- **Multiplicative algebraic continuous greedy bound** over any ordered field `β`:
against an independent set `O` optimal among independent subsets of `{i | i ∈ xs}`,
`(1 - (1 - 1/N)^N - r.choose 2 / N) * f O ≤ multilinearExt f (continuousGreedy f indep xs N)`.
Uses exact `multilinearPartial` gradients (no sampling or running-time/query claim). -/
theorem continuousGreedy_approx {f : Finset ι → β} (hf : IsSubmodular f)
    (hmono : Monotone f) (hf0 : 0 ≤ f ∅) {M : Matroid ι} {indep : Finset ι → Bool}
    (hM : ∀ S : Finset ι, indep S = true ↔ M.Indep (S : Set ι))
    {xs : List ι} {N : ℕ} (hN : 0 < N)
    {O : Finset ι} (hO : M.Indep (O : Set ι)) (hOxs : (O : Set ι) ⊆ {i | i ∈ xs})
    (hOmax : ∀ J : Finset ι, M.Indep (J : Set ι) → (J : Set ι) ⊆ {i | i ∈ xs} → f J ≤ f O) :
    (1 - (1 - 1 / (N : β)) ^ N - (((matroidRk M Finset.univ).choose 2 : ℕ) : β) / (N : β)) * f O ≤
      multilinearExt f (continuousGreedy f indep xs N) := by
  have hO0 : 0 ≤ f O := nonneg_of_empty_nonneg_of_monotone hf0 hmono O
  have h := continuousGreedy_approx_additive hf hmono hf0 hM hN hO0
    (fun i hixs hi => by
      have hsub : (({i} : Finset ι) : Set ι) ⊆ {k | k ∈ xs} := by simpa using hixs
      linarith [hOmax {i} (by simpa using hi) hsub]) hO hOxs
  have heq : (((matroidRk M Finset.univ).choose 2 : ℕ) : β) * f O / (N : β) =
      (((matroidRk M Finset.univ).choose 2 : ℕ) : β) / (N : β) * f O := by
    rw [div_mul_eq_mul_div]
  linarith

/-- **Ordered-field continuous greedy + pipage rounding bound**: against an independent set `O`
optimal among independent subsets of `{i | i ∈ xs}`,
`(1 - (1 - 1/N)^N - r.choose 2 / N) * f O ≤ f (continuousGreedyRounded f M indep xs N)`. -/
theorem continuousGreedyRounded_approx {f : Finset ι → β} (hf : IsSubmodular f)
    (hmono : Monotone f) (hf0 : 0 ≤ f ∅) {M : Matroid ι} {indep : Finset ι → Bool}
    (hM : ∀ S : Finset ι, indep S = true ↔ M.Indep (S : Set ι))
    {xs : List ι} {N : ℕ} (hN : 0 < N)
    {O : Finset ι} (hO : M.Indep (O : Set ι)) (hOxs : (O : Set ι) ⊆ {i | i ∈ xs})
    (hOmax : ∀ J : Finset ι, M.Indep (J : Set ι) → (J : Set ι) ⊆ {i | i ∈ xs} → f J ≤ f O) :
    (1 - (1 - 1 / (N : β)) ^ N - (((matroidRk M Finset.univ).choose 2 : ℕ) : β) / (N : β)) * f O ≤
      f (continuousGreedyRounded f M indep xs N) :=
  (continuousGreedy_approx hf hmono hf0 hM hN hO hOxs hOmax).trans
    (multilinearExt_le_continuousGreedyRounded hf hM xs hN)

end OrderedField

/-! ## Real `(1 - 1/e)` bounds for continuous greedy and pipage rounding -/

section RealBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Continuous Greedy `(1 - 1/e - C/N)` Fractional Guarantee**
([CalinescuChekuriPalVondrak2011], Section 3.1): for every monotone submodular `f : Finset ι → ℝ`
(`0 ≤ f ∅`), finite matroid `M`, `N ≥ 1`, and independent set `O` optimal within `xs`,
`(1 - Real.exp (-1) - r.choose 2 / N) * f O ≤ multilinearExt f (continuousGreedy f indep xs N)`.
Evaluates exact `multilinearPartial` gradients rather than Monte Carlo sampling estimates, and
makes no query-complexity or running-time claim. -/
theorem one_sub_exp_neg_one_sub_mul_le_continuousGreedy {f : Finset ι → ℝ} (hf : IsSubmodular f)
    (hmono : Monotone f) (hf0 : 0 ≤ f ∅) {M : Matroid ι} {indep : Finset ι → Bool}
    (hM : ∀ S : Finset ι, indep S = true ↔ M.Indep (S : Set ι))
    {xs : List ι} {N : ℕ} (hN : 0 < N)
    {O : Finset ι} (hO : M.Indep (O : Set ι)) (hOxs : (O : Set ι) ⊆ {i | i ∈ xs})
    (hOmax : ∀ J : Finset ι, M.Indep (J : Set ι) → (J : Set ι) ⊆ {i | i ∈ xs} → f J ≤ f O) :
    (1 - Real.exp (-1) - (((matroidRk M Finset.univ).choose 2 : ℕ) : ℝ) / (N : ℝ)) * f O ≤
      multilinearExt f (continuousGreedy f indep xs N) := by
  have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hfactor : (0 : ℝ) ≤ 1 - 1 / (N : ℝ) := Nat.one_sub_one_div_cast_nonneg N
  have hexp : (1 - 1 / (N : ℝ)) ^ N ≤ Real.exp (-1) := by
    calc (1 - 1 / (N : ℝ)) ^ N
        ≤ (Real.exp (-(1 / (N : ℝ)))) ^ N :=
          pow_le_pow_left₀ hfactor (Real.one_sub_le_exp_neg (1 / (N : ℝ))) N
      _ = Real.exp ((N : ℝ) * (-(1 / (N : ℝ)))) := (Real.exp_natCast_mul N _).symm
      _ = Real.exp (-1) := by congr 1; field_simp [hNne]
  have hO0 : 0 ≤ f O := nonneg_of_empty_nonneg_of_monotone hf0 hmono O
  have hcoef : 1 - Real.exp (-1) - (((matroidRk M Finset.univ).choose 2 : ℕ) : ℝ) / (N : ℝ) ≤
      1 - (1 - 1 / (N : ℝ)) ^ N - (((matroidRk M Finset.univ).choose 2 : ℕ) : ℝ) / (N : ℝ) := by
    linarith
  exact (mul_le_mul_of_nonneg_right hcoef hO0).trans
    (continuousGreedy_approx hf hmono hf0 hM hN hO hOxs hOmax)

/-- **Calinescu–Chekuri–Pál–Vondrák Continuous Greedy + Pipage Rounding Guarantee**
([CalinescuChekuriPalVondrak2011], Section 3): for every monotone submodular `f : Finset ι → ℝ`
(`0 ≤ f ∅`), finite matroid `M`, `N ≥ 1`, and independent set `O` optimal within `xs`,
`continuousGreedyRounded f M indep xs N` is independent in `M` and achieves
`(1 - Real.exp (-1) - r.choose 2 / N) * f O ≤ f (continuousGreedyRounded f M indep xs N)`.
Evaluates exact `multilinearPartial` gradients rather than Monte Carlo sampling estimates, and
makes no query-complexity or running-time claim. -/
theorem one_sub_exp_neg_one_sub_mul_le_continuousGreedyRounded {f : Finset ι → ℝ}
    (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {M : Matroid ι} {indep : Finset ι → Bool}
    (hM : ∀ S : Finset ι, indep S = true ↔ M.Indep (S : Set ι))
    {xs : List ι} {N : ℕ} (hN : 0 < N)
    {O : Finset ι} (hO : M.Indep (O : Set ι)) (hOxs : (O : Set ι) ⊆ {i | i ∈ xs})
    (hOmax : ∀ J : Finset ι, M.Indep (J : Set ι) → (J : Set ι) ⊆ {i | i ∈ xs} → f J ≤ f O) :
    (1 - Real.exp (-1) - (((matroidRk M Finset.univ).choose 2 : ℕ) : ℝ) / (N : ℝ)) * f O ≤
      f (continuousGreedyRounded f M indep xs N) :=
  (one_sub_exp_neg_one_sub_mul_le_continuousGreedy hf hmono hf0 hM hN hO hOxs hOmax).trans
    (multilinearExt_le_continuousGreedyRounded hf hM xs hN)

/-- **`(1 - 1/e - ε)` corollary**: for every `ε > 0`, there exists a step count `N ≥ 1` such that
`continuousGreedyRounded f M indep xs N` is independent in `M` and achieves at least
`(1 - Real.exp (-1) - ε) * f O` (using exact `multilinearPartial` gradients; no sampling or
running-time/query claim). -/
theorem exists_continuousGreedyRounded_eps {f : Finset ι → ℝ} (hf : IsSubmodular f)
    (hmono : Monotone f) (hf0 : 0 ≤ f ∅) {M : Matroid ι} {indep : Finset ι → Bool}
    (hM : ∀ S : Finset ι, indep S = true ↔ M.Indep (S : Set ι))
    {xs : List ι} {O : Finset ι} (hO : M.Indep (O : Set ι)) (hOxs : (O : Set ι) ⊆ {i | i ∈ xs})
    (hOmax : ∀ J : Finset ι, M.Indep (J : Set ι) → (J : Set ι) ⊆ {i | i ∈ xs} → f J ≤ f O)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧
      M.Indep ((continuousGreedyRounded f M indep xs N : Finset ι) : Set ι) ∧
      (1 - Real.exp (-1) - ε) * f O ≤ f (continuousGreedyRounded f M indep xs N) := by
  set C : ℕ := (matroidRk M Finset.univ).choose 2
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((C : ℝ) / ε)
  refine ⟨N + 1, Nat.succ_pos N, continuousGreedyRounded_indep f hM xs (Nat.succ_pos N), ?_⟩
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  have hdiv : (C : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ ε := by
    rw [div_le_iff₀ hN1_pos]
    have h1 : (C : ℝ) < ε * (N : ℝ) := by
      have := (div_lt_iff₀ hε).mp hN_gt
      linarith
    have h2 : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
    nlinarith
  have hO0 : 0 ≤ f O := nonneg_of_empty_nonneg_of_monotone hf0 hmono O
  exact (mul_le_mul_of_nonneg_right (by linarith) hO0).trans
    (one_sub_exp_neg_one_sub_mul_le_continuousGreedyRounded hf hmono hf0 hM (Nat.succ_pos N)
      hO hOxs hOmax)

end RealBounds

end Cslib.Algorithms.Lean.Submodular
