/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Algorithms.Lean.Query.Submodular.ApproxMatroidGreedy
import CslibFrontier.Algorithms.Lean.Submodular.ContinuousGreedy
import CslibFrontier.Algorithms.Lean.Submodular.MatroidGreedy
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum
meta import CslibFrontier.Algorithms.Lean.Query.Submodular.ApproxMatroidGreedy
meta import CslibFrontier.Algorithms.Lean.Submodular.ContinuousGreedy
meta import CslibFrontier.Algorithms.Lean.Submodular.MatroidGreedy

/-!
# Tests for `α/(p+α)` Greedy, Multilinear Extension, Pipage Rounding, and Continuous Greedy

This file is itself a `module` client, verifying module-system usability alongside concrete checks:
1. `α/(p+α)` greedy over `p`-systems with an `α`-approximate marginal-gain oracle (`α = 1/2` and
   `α = 1`), including executable `#guard` checks on `marginalGainMatroidGreedyQuery` verifying
   separate marginal-gain (`SumQuery.countInl`) and independence (`SumQuery.countInr`) query counts.
2. `multilinearExt`, `multilinearPartial`, and `multilinearSecondPartial` on the tight 3-element
   partition-matroid coverage objective (`matroidTightCover`), including indicator agreement,
   nonpositivity of mixed second partials, `matroidPolytope` membership and non-membership
   witnesses, and boundary witnesses for `pipageRound` on a **non-monotone** submodular cut
   objective and on a **matroid with a loop**.
3. Discretized `continuousGreedy` and `continuousGreedyRounded` at `N = 2` on the `1/2`-tight
   greedy instance over `ℚ`: executable evaluation gives `![1/2, 1/2, 1]` with
   `multilinearExt = 3/2`, `continuousGreedyRounded_indep` and
   `multilinearExt_le_continuousGreedyRounded` yield an independent set strictly beating the
   worst-case greedy value `1` (`exists_tight_submodularMatroidGreedy`), and a non-vacuous
   instantiation of the `(1 - Real.exp (-1) - ε)` theorem over `ℝ`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SubmodularContinuousGreedy

open Cslib Cslib.Query Cslib.Algorithms.Lean.Submodular Cslib.Algorithms.Lean.Matroid

/-! ## 1. `α / (p + α)` approximate greedy and separate oracle query counts -/

/-- Rational-valued version of `matroidTightObjective` (`Fin 3`, blocks `{0, 1}` and `{2}`). -/
private def tightObjQ : Finset (Fin 3) → ℚ :=
  weightedCoverage matroidTightCover fun _ => 1

private theorem isSubmodular_tightObjQ : IsSubmodular tightObjQ :=
  isSubmodular_weightedCoverage _ fun _ => zero_le_one

private theorem monotone_tightObjQ : Monotone tightObjQ :=
  monotone_weightedCoverage _ fun _ => zero_le_one

/-- A `1/2`-approximate marginal-gain oracle that halves the gain of element `1` and reports exact
marginal gains for `0` and `2`. -/
private def halfGain (S : Finset (Fin 3)) (c : Fin 3) : ℚ :=
  if c = 1 then (1 / 2 : ℚ) * marginalGain tightObjQ S c else marginalGain tightObjQ S c

private theorem halfGain_bounds (S : Finset (Fin 3)) (c : Fin 3) :
    (1 / 2 : ℚ) * marginalGain tightObjQ S c ≤ halfGain S c ∧
      halfGain S c ≤ marginalGain tightObjQ S c := by
  have hnn : (0 : ℚ) ≤ marginalGain tightObjQ S c :=
    marginalGain_nonneg_of_monotone monotone_tightObjQ S c
  unfold halfGain
  split_ifs <;> constructor <;> linarith

private def approxOracle : {ι : Type} → MarginalGainIndepQuery (Fin 3) ℚ ι → ι :=
  SumQuery.combine (MarginalGainQuery.oracleOf halfGain)
    (IndepQuery.oracleOf matroidTightIndep)

section ApproxChecks
set_option linter.hashCommand false

-- Under `halfGain`, round 0 sees gains `(1, 1/2, 1)` on `[1, 0, 2]`, so it picks `0` over `1`
-- (whereas exact greedy on `[1, 0, 2]` picks `1` first!), then picks `2`, giving `{0, 2}` (val 1).
#guard marginalGainMatroidGreedy halfGain matroidTightIndep [1, 0, 2] == {0, 2}
#guard marginalGainMatroidGreedy (marginalGain tightObjQ) matroidTightIndep [1, 0, 2] == {1, 2}
#guard (marginalGainMatroidGreedyQuery [1, 0, 2]).eval approxOracle == ({0, 2} : Finset (Fin 3))

-- Separate query counts: `3 + 2 + 1 = 6` independence queries (`countInr`) and
-- `3 + 1 + 0 = 4` marginal-gain queries (`countInl`), invariant under ground-list duplicates.
#guard SumQuery.countInr approxOracle (marginalGainMatroidGreedyQuery [1, 0, 2]) == 6
#guard SumQuery.countInl approxOracle (marginalGainMatroidGreedyQuery [1, 0, 2]) == 4
#guard SumQuery.countInr approxOracle (marginalGainMatroidGreedyQuery [1, 0, 1, 2, 0]) == 6
#guard SumQuery.countInl approxOracle (marginalGainMatroidGreedyQuery [1, 0, 1, 2, 0]) == 4
#guard (marginalGainMatroidGreedyQuery ([] : List (Fin 3))).countQueries approxOracle == 0

end ApproxChecks

/-- Applying the `α / (p + α)` bound at `p = 1`, `α = 1/2` gives `(1/3) * f {1, 2} ≤ f G`. -/
example : ((1 / 2 : ℚ) / ((1 : ℕ) + (1 / 2 : ℚ))) * tightObjQ {1, 2} ≤
    tightObjQ ((marginalGainMatroidGreedyQuery [1, 0, 2]).eval approxOracle) :=
  div_add_mul_le_eval_marginalGainMatroidGreedyQuery isSubmodular_tightObjQ monotone_tightObjQ
    (by decide) ((isPSystem_matroid matroidTightMatroid).of_iff matroidTightIndep_iff)
    (by norm_num) (fun S c _ _ _ => (halfGain_bounds S c).1)
    (fun S c _ _ _ => (halfGain_bounds S c).2) (by decide) (by decide)

/-- Recovering `1 / (p + 1)` directly from `div_add_mul_le_marginalGainMatroidGreedy` at `α = 1`. -/
example : ((1 : ℚ) / ((1 : ℕ) + 1 : ℚ)) * tightObjQ {1, 2} ≤
    tightObjQ (marginalGainMatroidGreedy (marginalGain tightObjQ) matroidTightIndep [0, 1, 2]) :=
  div_add_mul_le_marginalGainMatroidGreedy isSubmodular_tightObjQ monotone_tightObjQ (by decide)
    ((isPSystem_matroid matroidTightMatroid).of_iff matroidTightIndep_iff) zero_lt_one
    (fun _ _ _ _ _ => by simp) (fun _ _ _ _ _ => le_rfl) (by decide) (by decide)

/-! ## 2. Multilinear extension, polytope membership, and pipage-rounding boundary witnesses -/

/-- The fractional vector `![1/2, 1/2, 1]` produced by 2-step continuous greedy. -/
private def fracVec : Fin 3 → ℚ := ![1 / 2, 1 / 2, 1]

private theorem tightObjQ_eq_cast (S : Finset (Fin 3)) :
    tightObjQ S = (matroidTightObjective S : ℚ) := by
  simp [tightObjQ, matroidTightObjective, weightedCoverage]

/-- Indicator identity on `{1, 2}`: `multilinearExt tightObjQ 1_{1,2} = 2`. -/
example : multilinearExt tightObjQ (Set.indicator (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) 1) =
    2 := by
  rw [multilinearExt_indicator, tightObjQ_eq_cast]
  have h : matroidTightObjective {1, 2} = 2 := by decide
  rw [h]
  norm_num

/-- Closed-form formula for `multilinearExt tightObjQ x`:
item `0` is covered unless neither `0` nor `2` is chosen (`1 - (1 - x 0) * (1 - x 2)`),
and item `1` is covered iff `1` is chosen (`x 1`). -/
private theorem multilinearExt_tightObjQ_formula (x : Fin 3 → ℚ) :
    multilinearExt tightObjQ x = 1 - (1 - x 0) * (1 - x 2) + x 1 := by
  have huniv : (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  unfold multilinearExt subsetWeight
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [tightObjQ_eq_cast,
    show (∅ : Finset (Fin 3))ᶜ = {0, 1, 2} by decide,
    show ({0} : Finset (Fin 3))ᶜ = {1, 2} by decide,
    show ({1} : Finset (Fin 3))ᶜ = {0, 2} by decide,
    show ({2} : Finset (Fin 3))ᶜ = {0, 1} by decide,
    show ({0, 1} : Finset (Fin 3))ᶜ = {2} by decide,
    show ({0, 2} : Finset (Fin 3))ᶜ = {1} by decide,
    show ({1, 2} : Finset (Fin 3))ᶜ = {0} by decide,
    show ({0, 1, 2} : Finset (Fin 3))ᶜ = ∅ by decide,
    show matroidTightObjective ∅ = 0 by decide,
    show matroidTightObjective {0} = 1 by decide,
    show matroidTightObjective {1} = 1 by decide,
    show matroidTightObjective {2} = 1 by decide,
    show matroidTightObjective {0, 1} = 2 by decide,
    show matroidTightObjective {0, 2} = 1 by decide,
    show matroidTightObjective {1, 2} = 2 by decide,
    show matroidTightObjective {0, 1, 2} = 2 by decide]
  simp only [Finset.prod_empty, Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset _)),
    Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset _)),
    Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({2} : Finset _)),
    Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset _)),
    Finset.prod_singleton]
  push_cast
  ring

/-- Explicit evaluation: `multilinearExt tightObjQ ![1/2, 1/2, 1] = 3/2`. -/
private theorem multilinearExt_fracVec : multilinearExt tightObjQ fracVec = 3 / 2 := by
  rw [multilinearExt_tightObjQ_formula]
  norm_num [fracVec]

/-- Explicit non-positive cross-partial on `{0, 2}` (which both cover item `0`). -/
example : multilinearSecondPartial tightObjQ fracVec 0 2 ≤ 0 :=
  multilinearSecondPartial_nonpos isSubmodular_tightObjQ
    (fun i => by fin_cases i <;> norm_num [fracVec])
    (fun i => by fin_cases i <;> norm_num [fracVec]) (by decide)

/-- `fracVec = ![1/2, 1/2, 1]` lies in `matroidPolytope matroidTightMatroid` as the midpoint of the
indicators of independent sets `{0, 2}` and `{1, 2}`. -/
example : fracVec ∈ matroidPolytope (β := ℚ) matroidTightMatroid := by
  have h02 : Set.indicator (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) (1 : Fin 3 → ℚ) ∈
      matroidPolytope (β := ℚ) matroidTightMatroid :=
    indicator_mem_matroidPolytope ((matroidTightIndep_iff _).mp (by decide))
  have h12 : Set.indicator (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) (1 : Fin 3 → ℚ) ∈
      matroidPolytope (β := ℚ) matroidTightMatroid :=
    indicator_mem_matroidPolytope ((matroidTightIndep_iff _).mp (by decide))
  have hmid := convex_matroidPolytope (β := ℚ) matroidTightMatroid h02 h12
    (a := (1 / 2 : ℚ)) (b := (1 / 2 : ℚ)) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((1 / 2 : ℚ) • Set.indicator (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) 1 +
      (1 / 2 : ℚ) • Set.indicator (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) 1) = fracVec := by
    ext i
    fin_cases i <;> norm_num [fracVec, Set.indicator_apply]
  rwa [heq] at hmid

/-- Boundary witness: `![1, 1, 0]` is NOT in `matroidPolytope matroidTightMatroid` because
`{0, 1}` has rank `1` while its coordinate sum is `2`. -/
example : (![1, 1, 0] : Fin 3 → ℚ) ∉ matroidPolytope (β := ℚ) matroidTightMatroid := by
  intro hmem
  have hsum := hmem.2 {0, 1}
  have hrk : matroidRk matroidTightMatroid ({0, 1} : Finset (Fin 3)) ≤ 1 := by
    have hbasis : matroidTightMatroid.IsBasis' (({0} : Finset (Fin 3)) : Set (Fin 3))
        (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
      refine ⟨⟨(matroidTightIndep_iff {0}).mp (by decide),
          Finset.coe_subset.mpr (by decide)⟩,
        fun J ⟨hJ_ind, hJ_sub⟩ h0J e heJ => ?_⟩
      have he01 : e = 0 ∨ e = 1 := by simpa using hJ_sub heJ
      rcases he01 with rfl | rfl
      · simp
      · have h01 : matroidTightMatroid.Indep (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) :=
          hJ_ind.subset (by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx1
            · exact h0J (by simp)
            · exact (Finset.mem_singleton.mp hx1) ▸ heJ)
        exact absurd ((matroidTightIndep_iff {0, 1}).mpr h01) (by decide)
    have hcast : ((matroidRk matroidTightMatroid {0, 1} : ℕ) : ℕ∞) = 1 := by
      rw [matroidRk_cast, ← hbasis.encard_eq_eRk]
      simp
    exact le_of_eq (Nat.cast_injective hcast)
  have hsum_val : ∑ i ∈ ({0, 1} : Finset (Fin 3)), (![1, 1, 0] : Fin 3 → ℚ) i = 2 := by
    rw [Finset.sum_pair (by decide)]
    norm_num
  rw [hsum_val] at hsum
  have hrkQ : (matroidRk matroidTightMatroid {0, 1} : ℚ) ≤ 1 := by exact_mod_cast hrk
  linarith

/-- Non-monotone submodular cut function on a single edge `{0, 1}`: `1` on singletons, `0` on
`∅` and `{0, 1}`. -/
private def cutObj (S : Finset (Fin 2)) : ℚ :=
  if S.card = 1 then 1 else 0

private theorem isSubmodular_cutObj : IsSubmodular cutObj := by
  intro A B
  have hcard : (A ∪ B).card + (A ∩ B).card = A.card + B.card := Finset.card_union_add_card_inter A B
  have hA : A.card ≤ 2 := (Finset.card_le_univ A).trans_eq (Fintype.card_fin 2)
  have hB : B.card ≤ 2 := (Finset.card_le_univ B).trans_eq (Fintype.card_fin 2)
  have hU : (A ∪ B).card ≤ 2 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
  have hI : (A ∩ B).card ≤ 2 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
  have hIA : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
  have hIB : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  simp only [cutObj]
  split_ifs <;> norm_num <;> omega

private theorem not_monotone_cutObj : ¬ Monotone cutObj := by
  intro hmono
  have hle : cutObj {0} ≤ cutObj {0, 1} := hmono (by decide)
  norm_num [cutObj] at hle

private theorem multilinearExt_cutObj_formula (x : Fin 2 → ℚ) :
    multilinearExt cutObj x = x 0 * (1 - x 1) + x 1 * (1 - x 0) := by
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  unfold multilinearExt subsetWeight
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [
    show (∅ : Finset (Fin 2))ᶜ = {0, 1} by decide,
    show ({0} : Finset (Fin 2))ᶜ = {1} by decide,
    show ({1} : Finset (Fin 2))ᶜ = {0} by decide,
    show ({0, 1} : Finset (Fin 2))ᶜ = ∅ by decide,
    show cutObj ∅ = 0 by decide,
    show cutObj {0} = 1 by decide,
    show cutObj {1} = 1 by decide,
    show cutObj {0, 1} = 0 by decide,
    Finset.prod_empty, Finset.prod_singleton]
  ring

/-- Boundary witness: `pipageRound` succeeds on the **non-monotone** submodular cut function
`cutObj` at `![1/2, 1/2]` over the free matroid on `Fin 2` (getting a singleton of value `1`). -/
example :
    let M : Matroid (Fin 2) := Matroid.freeOn Set.univ
    let I := pipageRound cutObj M ![1 / 2, 1 / 2]
    ¬ Monotone cutObj ∧ M.Indep (I : Set (Fin 2)) ∧ (1 / 2 : ℚ) ≤ cutObj I := by
  dsimp only
  set M : Matroid (Fin 2) := Matroid.freeOn Set.univ
  have h01 : Set.indicator (({0, 1} : Finset (Fin 2)) : Set (Fin 2)) (1 : Fin 2 → ℚ) ∈
      matroidPolytope (β := ℚ) M :=
    indicator_mem_matroidPolytope (Matroid.freeOn_indep_iff.mpr (Set.subset_univ _))
  have hmid := convex_matroidPolytope (β := ℚ) M (zero_mem_matroidPolytope M) h01
    (a := (1 / 2 : ℚ)) (b := (1 / 2 : ℚ)) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((1 / 2 : ℚ) • (0 : Fin 2 → ℚ) +
      (1 / 2 : ℚ) • Set.indicator (({0, 1} : Finset (Fin 2)) : Set (Fin 2)) 1) =
      ![1 / 2, 1 / 2] := by
    ext i
    fin_cases i <;> norm_num [Set.indicator_apply]
  rw [heq] at hmid
  refine ⟨not_monotone_cutObj, pipageRound_indep cutObj hmid, ?_⟩
  have hval : multilinearExt cutObj ![1 / 2, 1 / 2] = 1 / 2 := by
    rw [multilinearExt_cutObj_formula]
    norm_num
  exact le_of_eq_of_le hval.symm (multilinearExt_le_pipageRound isSubmodular_cutObj hmid)

/-- Boundary witness on a **matroid with a loop** (`0` is a loop, `1` is a nonloop):
`![1/2, 0]` is excluded from `matroidPolytope`, while `pipageRound` on `![0, 1/2]` returns an
independent set avoiding the loop `0` with value at least `1/2`. -/
example :
    let M : Matroid (Fin 2) := Matroid.freeOn {1}
    let I := pipageRound cutObj M ![0, 1 / 2]
    (![1 / 2, 0] : Fin 2 → ℚ) ∉ matroidPolytope (β := ℚ) M ∧
      M.Indep (I : Set (Fin 2)) ∧ (0 : Fin 2) ∉ I ∧ (1 / 2 : ℚ) ≤ cutObj I := by
  dsimp only
  set M : Matroid (Fin 2) := Matroid.freeOn {1}
  have hnotmem : (![1 / 2, 0] : Fin 2 → ℚ) ∉ matroidPolytope (β := ℚ) M := by
    intro hmem
    have hsum := hmem.2 {0}
    have hbasis : M.IsBasis' (∅ : Set (Fin 2)) (({0} : Finset (Fin 2)) : Set (Fin 2)) := by
      refine ⟨⟨M.empty_indep, Set.empty_subset _⟩, fun J ⟨hJ_ind, hJ_sub⟩ _ e heJ => ?_⟩
      have he0 : e = 0 := by simpa using hJ_sub heJ
      have he1 : e = 1 := by simpa [M] using Matroid.freeOn_indep_iff.mp hJ_ind heJ
      exact absurd (he0.symm.trans he1) (by decide)
    have hrk : matroidRk M ({0} : Finset (Fin 2)) = 0 := by
      have hcast : ((matroidRk M ({0} : Finset (Fin 2)) : ℕ) : ℕ∞) = 0 := by
        rw [matroidRk_cast, ← hbasis.encard_eq_eRk]
        simp
      exact Nat.cast_injective hcast
    simp [hrk] at hsum
    norm_num at hsum
  have h1 : Set.indicator (({1} : Finset (Fin 2)) : Set (Fin 2)) (1 : Fin 2 → ℚ) ∈
      matroidPolytope (β := ℚ) M :=
    indicator_mem_matroidPolytope (Matroid.freeOn_indep_iff.mpr (by simp))
  have hmid := convex_matroidPolytope (β := ℚ) M (zero_mem_matroidPolytope M) h1
    (a := (1 / 2 : ℚ)) (b := (1 / 2 : ℚ)) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((1 / 2 : ℚ) • (0 : Fin 2 → ℚ) +
      (1 / 2 : ℚ) • Set.indicator (({1} : Finset (Fin 2)) : Set (Fin 2)) 1) = ![0, 1 / 2] := by
    ext i
    fin_cases i <;> norm_num [Set.indicator_apply]
  rw [heq] at hmid
  have hind : M.Indep ((pipageRound cutObj M ![0, 1 / 2] : Finset (Fin 2)) : Set (Fin 2)) :=
    pipageRound_indep cutObj hmid
  have h0not : (0 : Fin 2) ∉ pipageRound cutObj M ![0, 1 / 2] := by
    intro h0
    have h01 : (0 : Fin 2) = 1 := by simpa [M] using Matroid.freeOn_indep_iff.mp hind h0
    exact absurd h01 (by decide)
  have hval : multilinearExt cutObj ![0, 1 / 2] = 1 / 2 := by
    rw [multilinearExt_cutObj_formula]
    norm_num
  refine ⟨hnotmem, hind, h0not,
    le_of_eq_of_le hval.symm (multilinearExt_le_pipageRound isSubmodular_cutObj hmid)⟩

/-! ## 3. Continuous greedy beating the `1/2` tight greedy instance + pipage rounding -/

section ContinuousGreedyChecks
set_option linter.hashCommand false

-- On the exact 1/2-tight instance (`submodularMatroidGreedy` gets `{0, 2}` of value `1` out of
-- `2`), 2-step `continuousGreedy` produces `![1/2, 1/2, 1]` with `multilinearExt = 3/2 > 1`.
#guard (continuousGreedy tightObjQ matroidTightIndep [0, 1, 2] 2 0,
    continuousGreedy tightObjQ matroidTightIndep [0, 1, 2] 2 1,
    continuousGreedy tightObjQ matroidTightIndep [0, 1, 2] 2 2) == (1 / 2, 1 / 2, 1)
#guard multilinearExt tightObjQ (continuousGreedy tightObjQ matroidTightIndep [0, 1, 2] 2) == 3 / 2

end ContinuousGreedyChecks

/-- On the tight greedy instance over `ℚ`, 2-step `continuousGreedyRounded` returns an independent
set (verified via `continuousGreedyRounded_indep` in this `module` client) with value at least
`3/2`, strictly exceeding the `1/2`-tight greedy value `1` (and hence attaining the optimum `2`). -/
example :
    let I := continuousGreedyRounded tightObjQ matroidTightMatroid matroidTightIndep [0, 1, 2] 2
    I = pipageRound tightObjQ matroidTightMatroid fracVec ∧
      matroidTightMatroid.Indep (I : Set (Fin 3)) ∧ (3 / 2 : ℚ) ≤ tightObjQ I := by
  dsimp only
  have hpart : ∀ x : Fin 3 → ℚ,
      multilinearPartial tightObjQ x 0 = 1 - x 2 ∧
      multilinearPartial tightObjQ x 1 = 1 ∧
      multilinearPartial tightObjQ x 2 = 1 - x 0 := by
    intro x
    simp only [multilinearPartial, multilinearExt_tightObjQ_formula]
    refine ⟨?_, ?_, ?_⟩ <;> simp [Function.update]
  have hstep1 : continuousGreedyIter tightObjQ matroidTightIndep [0, 1, 2] (1 / 2) 1 =
      ![1 / 2, 0, 1 / 2] := by
    have hgrad0 : multilinearPartial tightObjQ 0 = fun _ => (1 : ℚ) := by
      ext i
      obtain ⟨h0, h1, h2⟩ := hpart 0
      fin_cases i <;> norm_num [h0, h1, h2]
    have hbas0 : greedyMaxBasis matroidTightIndep (multilinearPartial tightObjQ 0) [0, 1, 2] =
        {0, 2} := by
      rw [hgrad0, greedyMaxBasis_eq_insertionSort]
      have hsort : List.insertionSort (fun (_ _ : Fin 3) => (1 : ℚ) ≤ 1) [0, 1, 2] = [0, 1, 2] := by
        simp only [List.insertionSort_cons, List.insertionSort_nil, List.orderedInsert_cons,
          List.orderedInsert_nil]
        norm_num
      rw [hsort]
      decide
    ext i
    simp only [continuousGreedyIter, continuousGreedyStep, hbas0, addOn]
    fin_cases i <;> norm_num
  have hcg : continuousGreedy tightObjQ matroidTightIndep [0, 1, 2] 2 = fracVec := by
    have hgrad1 : multilinearPartial tightObjQ ![1 / 2, 0, 1 / 2] = ![1 / 2, 1, 1 / 2] := by
      ext i
      obtain ⟨h0, h1, h2⟩ := hpart ![1 / 2, 0, 1 / 2]
      fin_cases i <;> norm_num [h0, h1, h2]
    have hbas1 : greedyMaxBasis matroidTightIndep
        (multilinearPartial tightObjQ ![1 / 2, 0, 1 / 2]) [0, 1, 2] = {1, 2} := by
      rw [hgrad1, greedyMaxBasis_eq_insertionSort]
      have hsort : List.insertionSort (fun a b : Fin 3 =>
          (![1 / 2, 1, 1 / 2] : Fin 3 → ℚ) b ≤ (![1 / 2, 1, 1 / 2] : Fin 3 → ℚ) a) [0, 1, 2] =
          [1, 0, 2] := by
        simp only [List.insertionSort_cons, List.insertionSort_nil, List.orderedInsert_cons,
          List.orderedInsert_nil]
        norm_num
      rw [hsort]
      decide
    have h2 : (1 / (2 : ℕ) : ℚ) = 1 / 2 := by norm_num
    rw [continuousGreedy, h2, continuousGreedyIter, hstep1, continuousGreedyStep, hbas1]
    ext i
    fin_cases i <;> norm_num [addOn, fracVec]
  refine ⟨by rw [continuousGreedyRounded, hcg],
    continuousGreedyRounded_indep tightObjQ matroidTightIndep_iff [0, 1, 2] (by decide), ?_⟩
  have hle := multilinearExt_le_continuousGreedyRounded isSubmodular_tightObjQ
    matroidTightIndep_iff [0, 1, 2] (by decide : 0 < 2)
  rwa [hcg, multilinearExt_fracVec] at hle

/-! ## 4. Non-vacuous real `(1 - 1/e - ε)` bound -/

/-- Non-vacuous `ε > 0` instantiation on `matroidTightMatroid` over `ℝ`. -/
example : ∃ N : ℕ, 0 < N ∧
    matroidTightMatroid.Indep
      ((continuousGreedyRounded (weightedCoverage matroidTightCover fun _ => (1 : ℝ))
        matroidTightMatroid matroidTightIndep [0, 1, 2] N : Finset (Fin 3)) : Set (Fin 3)) ∧
    (1 - Real.exp (-1) - 1 / 100) *
        weightedCoverage matroidTightCover (fun _ => (1 : ℝ)) {1, 2} ≤
      weightedCoverage matroidTightCover (fun _ => (1 : ℝ))
        (continuousGreedyRounded (weightedCoverage matroidTightCover fun _ => (1 : ℝ))
          matroidTightMatroid matroidTightIndep [0, 1, 2] N) := by
  refine exists_continuousGreedyRounded_eps
    (isSubmodular_weightedCoverage _ fun _ => zero_le_one)
    (monotone_weightedCoverage _ fun _ => zero_le_one) (by simp)
    matroidTightIndep_iff ((matroidTightIndep_iff _).mp (by decide))
    (fun x _ => by fin_cases x <;> simp)
    (fun J _ _ => by
      have hcard : (J.biUnion matroidTightCover).card ≤ 2 :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
      have hval : weightedCoverage matroidTightCover (fun _ => (1 : ℝ)) {1, 2} = 2 := by
        have hbi : ({1, 2} : Finset (Fin 3)).biUnion matroidTightCover = Finset.univ := by decide
        simp [weightedCoverage, hbi]
      rw [hval, weightedCoverage, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hcard) (by norm_num)

end CslibFrontierTests.SubmodularContinuousGreedy
