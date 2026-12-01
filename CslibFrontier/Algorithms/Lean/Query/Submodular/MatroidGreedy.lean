/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Query.Matroid.IndepQuery
public import CslibFrontier.Algorithms.Lean.Query.Submodular.ValueQuery
public import CslibFrontier.Algorithms.Lean.Query.SumQuery
public import CslibFrontier.Algorithms.Lean.Submodular.MatroidGreedy
public import Cslib.Algorithms.Lean.Query.Bounds
import CslibFrontier.Algorithms.Lean.Query.Submodular.ApproxMatroidGreedy
import Mathlib.Combinatorics.Matroid.Minor.Restrict

/-!
# Value- and Independence-Oracle Query Complexity of Matroid-Constrained Submodular Greedy

This module runs the Fisher–Nemhauser–Wolsey greedy algorithm `submodularMatroidGreedyM` in
`FreeM (SumQuery (ValueQuery α β) (IndepQuery α))`, so that value-oracle queries (`f S`) and
independence-oracle queries (`indep S`) are charged separately by `SumQuery.countInl` and
`SumQuery.countInr` ([FisherNemhauserWolsey1978]; [CalinescuChekuriPalVondrak2011], Appendix B).

With `n = xs.toFinset.card` distinct ground elements and greedy output `G`, the exact counts below
describe this implementation, which re-tests every remaining element in each round. They are not
claimed optimal: in a hereditary system an element found infeasible stays infeasible, so a variant
that drops such elements would make fewer independence queries.

1. Round `t` (current set of size `t`) makes exactly `n - t` independence queries, one per
   remaining element, and the algorithm runs rounds `t = 0, …, |G|` (the last one finds no
   feasible element, or tests nothing when `|G| = n`). Hence exactly
   `∑ t ∈ range (|G| + 1), (n - t)` independence queries (`countInr_submodularMatroidGreedyQuery`).
   Under a matroid oracle, `|G|` is the rank `r` of the ground set, so the count is
   `∑ t ∈ range (r + 1), (n - t)` for any basis of size `r`.
2. Round `t` makes one value query per feasible candidate, so the number of value queries is
   `∑ t ∈ range |G|, |feasibleCandidates indep u S_t|` along the greedy chain
   (`countInl_submodularMatroidGreedyQuery`), at most the number of independence queries.
3. Both counts are at most `n (n + 1) / 2`, and the total is at most `n (n + 1)`
   (`submodularMatroidGreedyQuery_upperBound`).

## Main definitions

* `Cslib.Query.submodularMatroidGreedyQuery`: the greedy algorithm as a query program.

## Main results

* `eval_submodularMatroidGreedyQuery`: evaluation agrees with `submodularMatroidGreedy`.
* `countInr_submodularMatroidGreedyQuery`, `countInr_submodularMatroidGreedyQuery_of_isBasis'`:
  exact independence-query counts.
* `countInl_submodularMatroidGreedyQuery`, `countInl_le_countInr_submodularMatroidGreedyQuery`:
  exact value-query count and comparison.
* `two_mul_countInr_submodularMatroidGreedyQuery_le`,
  `two_mul_countInl_submodularMatroidGreedyQuery_le`,
  `countQueries_submodularMatroidGreedyQuery_le`, `submodularMatroidGreedyQuery_upperBound`:
  quadratic upper bounds.
* `half_le_eval_submodularMatroidGreedyQuery`,
  `div_card_succ_le_eval_submodularMatroidGreedyQuery`: the `1/2` (matroid) and `1/(k+1)`
  (intersection of `k` matroids) guarantees for the query program.

## References

* [FisherNemhauserWolsey1978] Marshall L. Fisher, George L. Nemhauser, and Laurence A. Wolsey,
  *An Analysis of Approximations for Maximizing Submodular Set Functions—II*, 1978. Attributed via
  [CalinescuChekuriPalVondrak2011]; not inspected (paywalled).
* [CalinescuChekuriPalVondrak2011] Gruia Calinescu, Chandra Chekuri, Martin Pál, and Jan Vondrák,
  *Maximizing a Monotone Submodular Function Subject to a Matroid Constraint*, 2011.
-/

public section

open Cslib.Algorithms.Lean.Submodular

namespace Cslib.Query

/-- Query signature with value queries `.inl (.value S)` and independence queries
`.inr (.indep S)`. -/
abbrev ValueIndepQuery (α β : Type) : Type → Type := SumQuery (ValueQuery α β) (IndepQuery α)

/-- The Fisher–Nemhauser–Wolsey greedy algorithm as a program asking value queries and
independence queries. -/
@[expose] def submodularMatroidGreedyQuery {α β : Type} [DecidableEq α] [LinearOrder β]
    (xs : List α) : FreeM (ValueIndepQuery α β) (Finset α) :=
  submodularMatroidGreedyM (fun S => SumQuery.liftInl (.value S))
    (fun S => SumQuery.liftInr (.indep S)) xs

section EvalAndCount

variable {α β : Type} [DecidableEq α] [LinearOrder β]

/-- Evaluation against any oracle agrees with the pure greedy algorithm on the answered value and
independence functions. -/
@[simp] theorem eval_submodularMatroidGreedyQuery
    (oracle : {ι : Type} → ValueIndepQuery α β ι → ι) (xs : List α) :
    (submodularMatroidGreedyQuery xs).eval oracle =
      submodularMatroidGreedy (fun S => oracle (.inl (.value S)))
        (fun S => oracle (.inr (.indep S))) xs :=
  Id.pure_injective <| by
    simp [submodularMatroidGreedyQuery,
      FreeM.isMonadHom_pure_eval oracle |>.map_submodularMatroidGreedyM _ _ xs]

theorem eval_combine_submodularMatroidGreedyQuery (f : Finset α → β) (indep : Finset α → Bool)
    (xs : List α) :
    (submodularMatroidGreedyQuery xs).eval
        (SumQuery.combine (ValueQuery.oracleOf f) (IndepQuery.oracleOf indep)) =
      submodularMatroidGreedy f indep xs := by
  simp

variable (oracle : {ι : Type} → ValueIndepQuery α β ι → ι)

/-! ### Per-round selector counts -/

private theorem countInl_scanCandidatesM (S : Finset α) (best : α) (bestVal : β)
    (cs : List α) :
    SumQuery.countInl oracle
      (scanCandidatesM (fun T => SumQuery.liftInl (.value T)) S best bestVal cs) = cs.length := by
  induction cs generalizing best bestVal with
  | nil => rfl
  | cons c cs ih =>
    simp only [scanCandidatesM, SumQuery.countInl_bind, SumQuery.countInl_liftInl]
    split_ifs <;> simp [ih, Nat.add_comm]

private theorem countInr_scanCandidatesM (S : Finset α) (best : α) (bestVal : β)
    (cs : List α) :
    SumQuery.countInr oracle
      (scanCandidatesM (fun T => SumQuery.liftInl (.value T)) S best bestVal cs) = 0 := by
  induction cs generalizing best bestVal with
  | nil => rfl
  | cons c cs ih =>
    simp only [scanCandidatesM, SumQuery.countInr_bind, SumQuery.countInr_liftInl]
    split_ifs <;> simp [ih]

private theorem eval_chooseExactM (S : Finset α) (c₀ : α) (cs : List α) :
    ((do
      let v₀ ← SumQuery.liftInl (G := IndepQuery α) (.value (insert c₀ S))
      let p ← scanCandidatesM (fun T => SumQuery.liftInl (.value T)) S c₀ v₀ cs
      return p.1 : FreeM (ValueIndepQuery α β) α)).eval oracle =
      (scanCandidates (fun T => oracle (.inl (.value T))) S c₀
        (oracle (.inl (.value (insert c₀ S)))) cs).1 := by
  have hscan : (scanCandidatesM (fun T => SumQuery.liftInl (G := IndepQuery α) (.value T))
      S c₀ (oracle (.inl (.value (insert c₀ S)))) cs).eval oracle =
      scanCandidates (fun T => oracle (.inl (.value T))) S c₀
        (oracle (.inl (.value (insert c₀ S)))) cs :=
    Id.pure_injective <| by
      simpa using (FreeM.isMonadHom_pure_eval oracle).map_scanCandidatesM
        (fun T => SumQuery.liftInl (.value T)) S c₀ (oracle (.inl (.value (insert c₀ S)))) cs
  simp [FreeM.eval_bind, FreeM.eval_lift, hscan]

private theorem countInl_chooseExactM (S : Finset α) (c₀ : α) (cs : List α) :
    SumQuery.countInl oracle (do
      let v₀ ← SumQuery.liftInl (G := IndepQuery α) (.value (insert c₀ S))
      let p ← scanCandidatesM (fun T => SumQuery.liftInl (.value T)) S c₀ v₀ cs
      return p.1) = (c₀ :: cs).length := by
  simp [countInl_scanCandidatesM, Nat.add_comm]

private theorem countInr_chooseExactM (S : Finset α) (c₀ : α) (cs : List α) :
    SumQuery.countInr oracle (do
      let v₀ ← SumQuery.liftInl (G := IndepQuery α) (.value (insert c₀ S))
      let p ← scanCandidatesM (fun T => SumQuery.liftInl (.value T)) S c₀ v₀ cs
      return p.1) = 0 := by
  simp [countInr_scanCandidatesM]

/-! ### Exact counts -/

/-- **Exact independence-query count.** With `n = xs.toFinset.card` distinct ground elements and
greedy output `G`, the query program makes exactly `∑ t ∈ range (|G| + 1), (n - t)` independence
queries: `n - t` in each round `t = 0, …, |G|`. -/
theorem countInr_submodularMatroidGreedyQuery (xs : List α) :
    SumQuery.countInr oracle (submodularMatroidGreedyQuery xs) =
      ∑ t ∈ Finset.range
        ((submodularMatroidGreedy (fun S => oracle (.inl (.value S)))
          (fun S => oracle (.inr (.indep S))) xs).card + 1), (xs.toFinset.card - t) :=
  countInr_approxMatroidGreedyM oracle (fun S c₀ cs => scanCandidates_fst_mem _ S c₀ _ cs)
    (eval_chooseExactM oracle) (countInr_chooseExactM oracle) xs

/-- **Exact value-query count.** Round `t` of the greedy algorithm makes one value query per
feasible candidate, so the query program makes exactly
`∑ t ∈ range n, |feasibleCandidates indep u S_t|` value queries along the greedy chain `S_t`, where
`u = xs.eraseDups`, `n = xs.toFinset.card`, and `indep`, `f` are the functions answered by the
oracle (rounds after the algorithm stops contribute `0`). -/
theorem countInl_submodularMatroidGreedyQuery (xs : List α) :
    SumQuery.countInl oracle (submodularMatroidGreedyQuery xs) =
      ∑ t ∈ Finset.range xs.toFinset.card,
        (feasibleCandidates (fun S => oracle (.inr (.indep S))) xs.eraseDups
          (submodularMatroidGreedyChain (fun S => oracle (.inl (.value S)))
            (fun S => oracle (.inr (.indep S))) xs.eraseDups t)).length :=
  countInl_approxMatroidGreedyM oracle (eval_chooseExactM oracle)
    (countInl_chooseExactM oracle) xs

/-- The query program makes at most as many value queries as independence queries. -/
theorem countInl_le_countInr_submodularMatroidGreedyQuery (xs : List α) :
    SumQuery.countInl oracle (submodularMatroidGreedyQuery xs) ≤
      SumQuery.countInr oracle (submodularMatroidGreedyQuery xs) :=
  countInl_le_countInr_approxMatroidGreedyM oracle (eval_chooseExactM oracle)
    (countInl_chooseExactM oracle) (countInr_chooseExactM oracle) xs

/-! ### Upper bounds -/

/-- At most `n (n + 1) / 2` independence queries, `n = xs.toFinset.card`, stated without
division. -/
theorem two_mul_countInr_submodularMatroidGreedyQuery_le (xs : List α) :
    2 * SumQuery.countInr oracle (submodularMatroidGreedyQuery xs) ≤
      xs.toFinset.card * (xs.toFinset.card + 1) :=
  two_mul_countInr_approxMatroidGreedyM_le oracle
    (fun S c₀ cs => scanCandidates_fst_mem _ S c₀ _ cs)
    (eval_chooseExactM oracle) (countInr_chooseExactM oracle) xs

/-- At most `n (n + 1) / 2` value queries, `n = xs.toFinset.card`, stated without division. -/
theorem two_mul_countInl_submodularMatroidGreedyQuery_le (xs : List α) :
    2 * SumQuery.countInl oracle (submodularMatroidGreedyQuery xs) ≤
      xs.toFinset.card * (xs.toFinset.card + 1) :=
  (Nat.mul_le_mul_left 2 (countInl_le_countInr_submodularMatroidGreedyQuery oracle xs)).trans
    (two_mul_countInr_submodularMatroidGreedyQuery_le oracle xs)

/-- Total query bound: at most `n (n + 1)` value and independence queries. -/
theorem countQueries_submodularMatroidGreedyQuery_le (xs : List α) :
    (submodularMatroidGreedyQuery xs).countQueries oracle ≤
      xs.toFinset.card * (xs.toFinset.card + 1) := by
  rw [← SumQuery.countInl_add_countInr]
  have h1 := two_mul_countInl_submodularMatroidGreedyQuery_le oracle xs
  have h2 := two_mul_countInr_submodularMatroidGreedyQuery_le oracle xs
  omega

/-- Uniform `Cslib.Query.UpperBound`: at most `m (m + 1)` total queries on ground lists of length
at most `m`. -/
theorem submodularMatroidGreedyQuery_upperBound :
    UpperBound (fun xs : List α => submodularMatroidGreedyQuery (β := β) xs)
      List.length (fun m => m * (m + 1)) :=
  UpperBound.of_pointwise
    (fun _ _ h => Nat.mul_le_mul h (Nat.succ_le_succ h))
    (fun oracle xs => (countQueries_submodularMatroidGreedyQuery_le oracle xs).trans
      (Nat.mul_le_mul (List.toFinset_card_le xs) (Nat.succ_le_succ (List.toFinset_card_le xs))))

end EvalAndCount

/-! ## Matroid oracles -/

section Matroid

variable {α β : Type} [DecidableEq α] [LinearOrder β]

/-- Under an independence oracle implementing `M`, the number of independence queries is
`∑ t ∈ range (r + 1), (n - t)`, where `r = B.card` for any basis `B` of the ground list. -/
theorem countInr_submodularMatroidGreedyQuery_of_isBasis' {M : Matroid α}
    (oracle : {ι : Type} → ValueIndepQuery α β ι → ι)
    (hM : ∀ S : Finset α, oracle (.inr (.indep S)) = true ↔ M.Indep (S : Set α)) (xs : List α)
    {B : Finset α} (hB : M.IsBasis' (B : Set α) {x | x ∈ xs}) :
    SumQuery.countInr oracle (submodularMatroidGreedyQuery xs) =
      ∑ t ∈ Finset.range (B.card + 1), (xs.toFinset.card - t) := by
  rw [countInr_submodularMatroidGreedyQuery]
  have hcard := (submodularMatroidGreedy_isBasis' hM
    (fun S => oracle (.inl (.value S))) xs).encard_eq_encard hB
  simp only [Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj] at hcard
  rw [hcard]

/-- **`1/2`-approximation for the query program** under a value oracle for a monotone submodular
`f` with `0 ≤ f ∅` and an independence oracle implementing `M`. -/
theorem half_le_eval_submodularMatroidGreedyQuery {β : Type} [Field β] [LinearOrder β]
    [IsStrictOrderedRing β] {f : Finset α → β} (hf : IsSubmodular f) (hmono : Monotone f)
    (hf0 : 0 ≤ f ∅) {M : Matroid α} {indepOracle : {ι : Type} → IndepQuery α ι → ι}
    (hM : IndepQuery.ImplementsMatroid indepOracle M) {xs : List α} {O : Finset α}
    (hO : M.Indep (O : Set α)) (hOxs : O ⊆ xs.toFinset) :
    f O / 2 ≤ f ((submodularMatroidGreedyQuery xs).eval
      (SumQuery.combine (ValueQuery.oracleOf f) indepOracle)) := by
  rw [eval_submodularMatroidGreedyQuery]
  exact half_le_submodularMatroidGreedy_of_matroid hf hmono hf0 (indep := fun S =>
    indepOracle (.indep S)) hM hO hOxs

/-- **`1/(k+1)`-approximation for the query program** over the intersection of `k ≥ 1`
matroids. -/
theorem div_card_succ_le_eval_submodularMatroidGreedyQuery {β : Type} [Field β] [LinearOrder β]
    [IsStrictOrderedRing β] {f : Finset α → β} (hf : IsSubmodular f) (hmono : Monotone f)
    (hf0 : 0 ≤ f ∅) {ι : Type} [Fintype ι] [Nonempty ι] {M : ι → Matroid α}
    {indepOracle : {κ : Type} → IndepQuery α κ → κ}
    (hM : ∀ S : Finset α, indepOracle (.indep S) = true ↔ ∀ i, (M i).Indep (S : Set α))
    {xs : List α} {O : Finset α} (hO : ∀ i, (M i).Indep (O : Set α)) (hOxs : O ⊆ xs.toFinset) :
    f O / (Fintype.card ι + 1) ≤ f ((submodularMatroidGreedyQuery xs).eval
      (SumQuery.combine (ValueQuery.oracleOf f) indepOracle)) := by
  rw [eval_submodularMatroidGreedyQuery]
  exact div_card_succ_le_submodularMatroidGreedy_of_iInter_matroid hf hmono hf0
    (indep := fun S => indepOracle (.indep S)) hM hO hOxs

end Matroid

end Cslib.Query
