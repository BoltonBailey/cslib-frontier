/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import CslibFrontier.Algorithms.Lean.Query.Submodular.ValueQuery
public import CslibFrontier.Algorithms.Lean.Query.SumQuery
public import Cslib.Algorithms.Lean.Query.Bounds
public import Cslib.Foundations.Control.Monad.IsMonadHom
public import Mathlib.Analysis.Complex.Exponential
import CslibFrontier.Foundations.Data.List.EraseDups
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Knapsack-Constrained Monotone Submodular Maximization

This module formalizes two classical approximation algorithms for maximizing a monotone submodular
set function `f : Finset α → β` with `0 ≤ f ∅` over a finite ground list `xs : List α` subject to a
linear knapsack budget `modularSum w S ≤ B` with strictly positive item weights `w : α → β`:

1. **Cost-benefit density greedy + best feasible singleton (`knapsackGreedy`, after
   [KhullerMossNaor1999], §2, Algorithm 1 and Theorem 3):** achieves
   `((1 - Real.exp (-1)) / 2) * f OPT ≤ f (knapsackGreedy f w B xs)` using at most `n * (n + 2)`
   value-oracle queries and exactly `n` item-weight queries (`n = xs.toFinset.card`).
2. **Partial enumeration + filtered density greedy (`sviridenkoGreedy`, after [Sviridenko2004], §2,
   Algorithm and Theorem 1):** evaluates all feasible subsets of size `≤ 2` and extends every
   feasible size-`3` seed `S₀` by running density greedy over remaining candidates filtered by
   `w(S₀) + w(e) ≤ B` and `3 * marginalGain f S₀ e ≤ f S₀`. Since `1 / e > 1 / 3`
   (`Real.exp_one_lt_d9`), this achieves
   `(1 - Real.exp (-1)) * f OPT ≤ f (sviridenkoGreedy f w B xs)` using at most `n ^ 5 + n`
   value-oracle queries and exactly `n` item-weight queries.

## Source mapping and scope

* **Generalization of [KhullerMossNaor1999]:** [KhullerMossNaor1999] (*The Budgeted Maximum
  Coverage Problem*, §2 Algorithm 1 / Theorem 3 and §3 Algorithm 2 / Theorem 4) states its
  `(1/2)(1 - 1/e)` modified-greedy and `(1 - 1/e)` partial-enumeration guarantees for **weighted
  set coverage** rather than arbitrary monotone submodular functions. Here
  `half_one_sub_exp_neg_one_mul_le_knapsackGreedy` proves the stronger general monotone submodular
  generalization (which specializes to `weightedCoverage` from
  `CslibFrontier.Algorithms.Lean.Submodular.Basic`).
* **Strictly positive weights (`∀ x ∈ xs, 0 < w x`):** both `knapsackGreedy` and
  `sviridenkoGreedy` require strictly positive item weights on `xs` (excluding zero-weight items
  `w x = 0`, matching the density denominators `W'_i / c_i` in [KhullerMossNaor1999] §2 and eq. (3)
  in [Sviridenko2004] p. 42, whereas [Sviridenko2004] eq. (1) on p. 41 writes nonnegative integer
  costs `c_i`).
* **Explicit marginal-gain filter in `sviridenkoGreedy`:** [Sviridenko2004] §2 (p. 42) runs density
  greedy from each feasible size-`3` seed `U` over all remaining elements `I \ U`, and its proof
  (p. 43) assumes without loss of generality that the first rejected item lies in `S*` (removing
  earlier non-optimal rejected items without affecting the run so inequality (5) applies). Here
  `sviridenkoGreedy` explicitly filters remaining candidates for each seed `S₀` upfront by
  `modularSum w S₀ + w e ≤ B` and `3 * marginalGain f S₀ e ≤ f S₀`; for the top-3 greedy seed
  `S₀ ⊆ OPT`, every `e ∈ OPT \ S₀` passes this filter (`exists_seed_card`), preserving both
  the `(1 - 1/e)` guarantee and the `O(n⁵)` value-oracle query bound.
* **Query model:** `Cslib.Query.WeightQuery` models item-weight lookups separately from
  set-function evaluations via `ValueWeightQuery α β := SumQuery (ValueQuery α β) (WeightQuery α β)`
  (read once upfront: `SumQuery.countInr = xs.toFinset.card`). Both `knapsackGreedyQuery` and
  `sviridenkoGreedyQuery` charge value-oracle evaluations separately (`SumQuery.countInl`), matching
  [Sviridenko2004]'s `O(n⁵)` count of "function value computations" (Abstract p. 41, §1 p. 42). No
  Word-RAM or Turing-machine running time is claimed.

## Main definitions

* `Cslib.Algorithms.Lean.Submodular.knapsackGreedy`, `knapsackGreedyM`: pure and monadic
  Khuller–Moss–Naor cost-benefit greedy + best-singleton algorithms.
* `Cslib.Algorithms.Lean.Submodular.sviridenkoGreedy`, `sviridenkoGreedyM`: pure and monadic
  Sviridenko partial-enumeration + filtered density greedy algorithms.
* `Cslib.Query.WeightQuery`, `Cslib.Query.ValueWeightQuery`, `Cslib.Query.knapsackGreedyQuery`,
  `Cslib.Query.sviridenkoGreedyQuery`: `FreeM` oracle query programs separating value-oracle queries
  from item-weight lookups.

## Main results

* `knapsackGreedy_subset_toFinset`, `modularSum_knapsackGreedy_le`,
  `half_one_sub_exp_neg_one_mul_le_knapsackGreedy`: feasibility and `(1/2)(1 - 1/e)` monotone
  submodular generalization of [KhullerMossNaor1999], §2, Algorithm 1 and Theorem 3.
* `sviridenkoGreedy_subset_toFinset`, `modularSum_sviridenkoGreedy_le`,
  `one_sub_exp_neg_one_mul_le_sviridenkoGreedy`: feasibility and `(1 - 1/e)` guarantee
  ([Sviridenko2004], §2, Theorem 1, pp. 42–43).
* `exists_sviridenkoGreedy_beats_knapsackGreedy`: concrete 3-element knapsack instance where
  `knapsackGreedy` achieves `12 / 20 < 1 - 1 / e` while `sviridenkoGreedy` achieves the optimum
  `20`.
* `eval_knapsackGreedyQuery`, `countInr_knapsackGreedyQuery_eq`,
  `two_mul_countInl_knapsackGreedyQuery_eq`, `countInl_knapsackGreedyQuery_le`,
  `knapsackGreedyQuery_upperBound`: soundness and separate value/weight query counts for
  `knapsackGreedyQuery`.
* `eval_sviridenkoGreedyQuery`, `countInr_sviridenkoGreedyQuery_eq`,
  `countInl_sviridenkoGreedyQuery_le`, `sviridenkoGreedyQuery_upperBound`: soundness and separate
  `O(n⁵)` value-query and exact `n` weight-query bounds for `sviridenkoGreedyQuery`
  ([Sviridenko2004], Abstract p. 41, §1 p. 42).

## References

* [KhullerMossNaor1999] Samir Khuller, Anna Moss, and Joseph (Seffi) Naor, *The Budgeted Maximum
  Coverage Problem*, Information Processing Letters 70(1), 39–45, 1999 (author manuscript, 8 pp.:
  §2, Algorithm 1, Lemmas 1–2, and Theorem 3, pp. 3–5; §3, Algorithm 2 and Theorem 4, pp. 5–7).
* [Sviridenko2004] Maxim Sviridenko, *A Note on Maximizing a Submodular Set Function Subject to a
  Knapsack Constraint*, Operations Research Letters 32(1), 41–43, 2004 (§1, eq. (1) and `O(n⁵)`
  function-value query bound, pp. 41–42; §2, Algorithm, eqs. (3)–(7), and Theorem 1, pp. 42–43).
-/

public section

open Cslib (IsMonadHom)

namespace Cslib.Algorithms.Lean.Submodular

/-! ## Generic `scanMax` combinator and pure/monadic building blocks -/

section BuildingBlocks

/-- Pure left-to-right argmax scan keeping `(best, bestVal)` maximizing `score`, breaking ties
toward earlier candidates. -/
private def scanMax {ι γ β : Type*} [LT β] [DecidableLT β]
    (step : ι → γ × β) (score : γ → β → β) (best : γ) (bestVal : β) : List ι → γ × β
  | [] => (best, bestVal)
  | x :: xs =>
    let p := step x
    if score best bestVal < score p.1 p.2 then scanMax step score p.1 p.2 xs
    else scanMax step score best bestVal xs

/-- Monadic left-to-right argmax scan executing `step` once per element of `xs`. -/
private def scanMaxM {ι γ β : Type} {m : Type → Type*} [Monad m] [LT β] [DecidableLT β]
    (step : ι → m (γ × β)) (score : γ → β → β) (best : γ) (bestVal : β) : List ι → m (γ × β)
  | [] => return (best, bestVal)
  | x :: xs => do
    let p ← step x
    if score best bestVal < score p.1 p.2 then scanMaxM step score p.1 p.2 xs
    else scanMaxM step score best bestVal xs

/-- Evaluate `evalSet (toSet x)` and pair the result with `x`. -/
private def evalPairM {ι α β : Type} {m : Type → Type*} [Monad m]
    (evalSet : Finset α → m β) (toSet : ι → Finset α) (x : ι) : m (ι × β) := do
  let v ← evalSet (toSet x)
  return (x, v)

/-- Feasible subsets of size `1` or `2` drawn from `u`. -/
private abbrev smallSeeds {α β : Type*} [DecidableEq α] [AddCommMonoid β] [LE β] [DecidableLE β]
    (w : α → β) (B : β) (u : List α) : List (Finset α) :=
  ((u.sublistsLen 1).map List.toFinset ++ (u.sublistsLen 2).map List.toFinset).filter
    (fun S => modularSum w S ≤ B)

/-- Feasible subsets of size `3` drawn from `u`. -/
private abbrev tripleSeeds {α β : Type*} [DecidableEq α] [AddCommMonoid β] [LE β] [DecidableLE β]
    (w : α → β) (B : β) (u : List α) : List (Finset α) :=
  ((u.sublistsLen 3).map List.toFinset).filter (fun S => modularSum w S ≤ B)

/-- Remaining candidates in `u \ S₀` that individually fit alongside `S₀` under budget `B`. -/
private abbrev seedCand {α β : Type*} [DecidableEq α] [AddCommMonoid β] [LE β] [DecidableLE β]
    (w : α → β) (B : β) (u : List α) (S₀ : Finset α) : List α :=
  (u.filter (· ∉ S₀)).filter (fun x => modularSum w S₀ + w x ≤ B)

/-- Sviridenko-filtered candidates for seed `S₀`: `w(S₀) + w(x) ≤ B` and
`3 * (f (insert x S₀) - f S₀) ≤ f S₀`. -/
private abbrev seedFilt {α β : Type*} [DecidableEq α] [Field β] [LinearOrder β]
    (f : Finset α → β) (w : α → β) (B : β) (u : List α) (S₀ : Finset α) : List α :=
  (seedCand w B u S₀).filter (fun x => 3 * (f (insert x S₀) - f S₀) ≤ f S₀)

/-- Argmax over `c₀ :: cs` of marginal density `(f (insert c S) - valS) / w c`. -/
private abbrev bestDensity {α β : Type*} [DecidableEq α] [Field β] [LinearOrder β]
    (f : Finset α → β) (w : α → β) (S : Finset α) (valS : β) (c₀ : α) (cs : List α) : α × β :=
  scanMax (fun c => (c, f (insert c S))) (fun x v => (v - valS) / w x) c₀ (f (insert c₀ S)) cs

/-- Pure density greedy loop starting from `(S, valS, wS)` over remaining unexamined candidates
`rem`: at each round picks the maximum-density candidate `best ∈ rem`, removes it from `rem`, and
inserts it into `S` iff `wS + w best ≤ B`. -/
private def densityGreedyLoop {α β : Type*} [DecidableEq α] [Field β] [LinearOrder β]
    (f : Finset α → β) (w : α → β) (B : β) :
    ℕ → Finset α → β → β → List α → Finset α × β
  | 0, S, valS, _, _ => (S, valS)
  | fuel + 1, S, valS, wS, rem =>
    match rem with
    | [] => (S, valS)
    | c₀ :: cs =>
      let p := bestDensity f w S valS c₀ cs
      let rem' := rem.filter (· ≠ p.1)
      if wS + w p.1 ≤ B then
        densityGreedyLoop f w B fuel (insert p.1 S) p.2 (wS + w p.1) rem'
      else
        densityGreedyLoop f w B fuel S valS wS rem'

/-- Pure single-seed extension step for Sviridenko's size-`3` seed scan. -/
private abbrev tripleSeedStep {α β : Type*} [DecidableEq α] [Field β] [LinearOrder β]
    (f : Finset α → β) (w : α → β) (B : β) (u : List α) (S₀ : Finset α) : Finset α × β :=
  let filt := seedFilt f w B u S₀
  densityGreedyLoop f w B filt.length S₀ (f S₀) (modularSum w S₀) filt

/-- Pure lookup table built by reading `w` on every element of `u`. -/
private def readWeights {α β : Type*} [DecidableEq α] [Zero β] (w : α → β) : List α → α → β
  | [] => fun _ => 0
  | x :: xs => fun y => if y = x then w x else readWeights w xs y

/-- Monadic lookup table querying `getWeight x` once for each element `x ∈ u`. -/
private def readWeightsM {α β : Type} {m : Type → Type*} [Monad m] [DecidableEq α] [Zero β]
    (getWeight : α → m β) : List α → m (α → β)
  | [] => return fun _ => 0
  | x :: xs => do
    let wx ← getWeight x
    let rest ← readWeightsM getWeight xs
    return fun y => if y = x then wx else rest y

/-- Monadic density greedy loop. -/
private def densityGreedyLoopM {α β : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    [Field β] [LinearOrder β]
    (evalSet : Finset α → m β) (w : α → β) (B : β) :
    ℕ → Finset α → β → β → List α → m (Finset α × β)
  | 0, S, valS, _, _ => return (S, valS)
  | fuel + 1, S, valS, wS, rem =>
    match rem with
    | [] => return (S, valS)
    | c₀ :: cs => do
      let v₀ ← evalSet (insert c₀ S)
      let p ← scanMaxM (evalPairM evalSet (insert · S)) (fun x v => (v - valS) / w x) c₀ v₀ cs
      let rem' := rem.filter (· ≠ p.1)
      if wS + w p.1 ≤ B then
        densityGreedyLoopM evalSet w B fuel (insert p.1 S) p.2 (wS + w p.1) rem'
      else
        densityGreedyLoopM evalSet w B fuel S valS wS rem'

/-- Monadic marginal-gain filter keeping `x ∈ cs` with `3 * (f (insert x S₀) - v₀) ≤ v₀`. -/
private def filterByGainM {α β : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    [Field β] [LinearOrder β]
    (evalSet : Finset α → m β) (S₀ : Finset α) (v₀ : β) : List α → m (List α)
  | [] => return []
  | x :: xs => do
    let vx ← evalSet (insert x S₀)
    let rest ← filterByGainM evalSet S₀ v₀ xs
    if 3 * (vx - v₀) ≤ v₀ then return x :: rest else return rest

/-- Monadic single-seed extension step for Sviridenko's size-`3` seed scan. -/
private def tripleSeedStepM {α β : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    [Field β] [LinearOrder β]
    (evalSet : Finset α → m β) (w : α → β) (B : β) (u : List α) (S₀ : Finset α) :
    m (Finset α × β) := do
  let v₀ ← evalSet S₀
  let filt ← filterByGainM evalSet S₀ v₀ (seedCand w B u S₀)
  densityGreedyLoopM evalSet w B filt.length S₀ v₀ (modularSum w S₀) filt

/-- Value-oracle-only body of `knapsackGreedyM` after weights `w` have been read. -/
private def knapsackGreedyBodyM {α β : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    [Field β] [LinearOrder β] (evalSet : Finset α → m β) (w : α → β) (B : β) (u : List α) :
    m (Finset α) :=
  let feas := u.filter (fun x => w x ≤ B)
  match feas with
  | [] => return ∅
  | c₀ :: cs => do
    let v0 ← evalSet ∅
    let vSing0 ← evalSet {c₀}
    let sing ← scanMaxM (evalPairM evalSet id) (fun _ v => v) {c₀} vSing0 (cs.map ({·}))
    let grd ← densityGreedyLoopM evalSet w B feas.length ∅ v0 0 feas
    return if sing.2 < grd.2 then grd.1 else sing.1

/-- Value-oracle-only body of `sviridenkoGreedyM` after weights `w` have been read. -/
private def sviridenkoGreedyBodyM {α β : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    [Field β] [LinearOrder β] (evalSet : Finset α → m β) (w : α → β) (B : β) (u : List α) :
    m (Finset α) :=
  let small := smallSeeds w B u
  let triples := tripleSeeds w B u
  if small.isEmpty && triples.isEmpty then
    return ∅
  else do
    let v0 ← evalSet ∅
    let best1 ← scanMaxM (evalPairM evalSet id) (fun _ v => v) ∅ v0 small
    let res ← scanMaxM (tripleSeedStepM evalSet w B u) (fun _ v => v) best1.1 best1.2 triples
    return res.1

end BuildingBlocks

/-! ## Khuller–Moss–Naor and Sviridenko algorithms -/

section Algorithms

/-- Pure Khuller–Moss–Naor cost-benefit density greedy + best feasible singleton algorithm
([KhullerMossNaor1999]) for monotone submodular maximization under knapsack budget `B`. -/
def knapsackGreedy {α β : Type*} [DecidableEq α] [Field β] [LinearOrder β]
    (f : Finset α → β) (w : α → β) (B : β) (xs : List α) : Finset α :=
  let feas := xs.eraseDups.filter (fun x => w x ≤ B)
  match feas with
  | [] => ∅
  | c₀ :: cs =>
    let sing := scanMax (fun S => (S, f S)) (fun _ v => v) {c₀} (f {c₀}) (cs.map ({·}))
    let grd := densityGreedyLoop f w B feas.length ∅ (f ∅) 0 feas
    if sing.2 < grd.2 then grd.1 else sing.1

@[simp] theorem knapsackGreedy_nil {α β : Type*} [DecidableEq α] [Field β] [LinearOrder β]
    (f : Finset α → β) (w : α → β) (B : β) : knapsackGreedy f w B [] = ∅ := by
  unfold knapsackGreedy
  rfl

/-- Monadic Khuller–Moss–Naor algorithm with separate value-oracle (`evalSet`) and item-weight
(`getWeight`) callbacks. -/
def knapsackGreedyM {α β : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    [Field β] [LinearOrder β]
    (evalSet : Finset α → m β) (getWeight : α → m β) (B : β) (xs : List α) : m (Finset α) := do
  let u := xs.eraseDups
  let w ← readWeightsM getWeight u
  knapsackGreedyBodyM evalSet w B u

/-- Pure Sviridenko partial-enumeration (size `≤ 3` seeds) + filtered density greedy algorithm
(after [Sviridenko2004], §2, p. 42) for monotone submodular maximization under knapsack budget `B`.
For each feasible size-`3` seed `S₀`, remaining candidates are filtered upfront by
`modularSum w S₀ + w e ≤ B` and `3 * marginalGain f S₀ e ≤ f S₀`. -/
def sviridenkoGreedy {α β : Type*} [DecidableEq α] [Field β] [LinearOrder β]
    (f : Finset α → β) (w : α → β) (B : β) (xs : List α) : Finset α :=
  let u := xs.eraseDups
  let small := smallSeeds w B u
  let triples := tripleSeeds w B u
  if small.isEmpty && triples.isEmpty then
    ∅
  else
    let best1 := scanMax (fun S => (S, f S)) (fun _ v => v) ∅ (f ∅) small
    (scanMax (tripleSeedStep f w B u) (fun _ v => v) best1.1 best1.2 triples).1

@[simp] theorem sviridenkoGreedy_nil {α β : Type*} [DecidableEq α] [Field β] [LinearOrder β]
    (f : Finset α → β) (w : α → β) (B : β) : sviridenkoGreedy f w B [] = ∅ := by
  unfold sviridenkoGreedy
  rfl

/-- Monadic Sviridenko partial-enumeration + filtered density greedy algorithm with separate
value-oracle (`evalSet`) and item-weight (`getWeight`) callbacks. -/
def sviridenkoGreedyM {α β : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    [Field β] [LinearOrder β]
    (evalSet : Finset α → m β) (getWeight : α → m β) (B : β) (xs : List α) : m (Finset α) := do
  let u := xs.eraseDups
  let w ← readWeightsM getWeight u
  sviridenkoGreedyBodyM evalSet w B u

end Algorithms

/-! ## Generic `scanMax` invariants and `List.sublistsLen` helpers -/

section ScanAndSublists

private theorem scanMax_inv {ι γ β : Type*} [LT β] [DecidableLT β]
    {step : ι → γ × β} {score : γ → β → β} (P : γ × β → Prop) :
    ∀ {best : γ} {bestVal : β} {xs : List ι},
      P (best, bestVal) → (∀ x ∈ xs, P (step x)) → P (scanMax step score best bestVal xs)
  | _, _, [], hbest, _ => hbest
  | _, _, x :: xs, hbest, hxs => by
    simp only [scanMax]
    split_ifs
    · exact scanMax_inv P (hxs x List.mem_cons_self) fun y hy => hxs y (List.mem_cons_of_mem x hy)
    · exact scanMax_inv P hbest fun y hy => hxs y (List.mem_cons_of_mem x hy)

private theorem scanMax_le {ι γ β : Type*} [LinearOrder β]
    (step : ι → γ × β) (score : γ → β → β) :
    ∀ (best : γ) (bestVal : β) (xs : List ι),
      score best bestVal ≤
        score (scanMax step score best bestVal xs).1 (scanMax step score best bestVal xs).2 ∧
      ∀ x ∈ xs, score (step x).1 (step x).2 ≤
        score (scanMax step score best bestVal xs).1 (scanMax step score best bestVal xs).2
  | _, _, [] => ⟨le_rfl, fun _ h => nomatch h⟩
  | best, bestVal, c :: cs => by
    simp only [scanMax]
    split_ifs with hlt
    · have ⟨h1, h2⟩ := scanMax_le step score (step c).1 (step c).2 cs
      exact ⟨hlt.le.trans h1, fun x hx => (List.mem_cons.mp hx).elim (· ▸ h1) (h2 x)⟩
    · have ⟨h1, h2⟩ := scanMax_le step score best bestVal cs
      exact ⟨h1, fun x hx => (List.mem_cons.mp hx).elim (· ▸ (not_lt.mp hlt).trans h1) (h2 x)⟩

private theorem mem_cons_le_scanMax {ι β : Type*} [LinearOrder β]
    (g : ι → β) (score : ι → β → β) (best : ι) (xs : List ι) :
    ∀ x ∈ best :: xs, score x (g x) ≤
      score (scanMax (fun c => (c, g c)) score best (g best) xs).1
        (scanMax (fun c => (c, g c)) score best (g best) xs).2 := fun x hx =>
  let ⟨h1, h2⟩ := scanMax_le (fun c => (c, g c)) score best (g best) xs
  (List.mem_cons.mp hx).elim (· ▸ h1) (h2 x)

private theorem scanMax_congr {ι γ β : Type*} [LT β] [DecidableLT β]
    {step₁ step₂ : ι → γ × β} {score₁ score₂ : γ → β → β} :
    ∀ (best : γ) (bestVal : β) (xs : List ι),
      (∀ x ∈ xs, step₁ x = step₂ x) → score₁ best bestVal = score₂ best bestVal →
      (∀ x ∈ xs, score₁ (step₁ x).1 (step₁ x).2 = score₂ (step₁ x).1 (step₁ x).2) →
      scanMax step₁ score₁ best bestVal xs = scanMax step₂ score₂ best bestVal xs
  | _, _, [], _, _, _ => rfl
  | best, bestVal, x :: xs, hstep, hscore_best, hscore_xs => by
    simp only [scanMax, ← hstep x List.mem_cons_self, hscore_best, hscore_xs x List.mem_cons_self]
    split_ifs <;> exact scanMax_congr _ _ xs (fun y hy => hstep y (List.mem_cons_of_mem x hy))
      (by first | exact hscore_xs x List.mem_cons_self | exact hscore_best)
      (fun y hy => hscore_xs y (List.mem_cons_of_mem x hy))

variable {α : Type*} [DecidableEq α]

private theorem bestDensity_spec {β : Type*} [Field β] [LinearOrder β]
    (f : Finset α → β) (w : α → β) (S : Finset α) (valS : β) (c₀ : α) (cs : List α) :
    let p := bestDensity f w S valS c₀ cs
    p.1 ∈ c₀ :: cs ∧ p.2 = f (insert p.1 S) ∧
    ∀ x ∈ c₀ :: cs, (f (insert x S) - valS) / w x ≤ (p.2 - valS) / w p.1 :=
  let h := scanMax_inv (P := fun q => q.1 ∈ c₀ :: cs ∧ q.2 = f (insert q.1 S))
    ⟨List.mem_cons_self, rfl⟩ fun _ hc => ⟨List.mem_cons_of_mem c₀ hc, rfl⟩
  ⟨h.1, h.2, mem_cons_le_scanMax (fun c => f (insert c S)) (fun x v => (v - valS) / w x) c₀ cs⟩

private theorem modularSum_insert_of_notMem {β : Type*} [AddCommMonoid β]
    (w : α → β) {S : Finset α} {x : α} (hx : x ∉ S) :
    modularSum w (insert x S) = modularSum w S + w x := by
  rw [modularSum, modularSum, Finset.sum_insert hx, add_comm]

private theorem disj_filter_ne_insert {S : Finset α} {rem : List α} {p : α}
    (hdisj : ∀ x ∈ rem, x ∉ S) :
    ∀ x ∈ rem.filter (· ≠ p), x ∉ insert p S := fun x hx hmem =>
  let ⟨hxm, hne⟩ := List.mem_filter.mp hx
  (Finset.mem_insert.mp hmem).elim (by simpa using hne) (hdisj x hxm)

private theorem mem_seedFilt {β : Type*} [Field β] [LinearOrder β]
    {f : Finset α → β} {w : α → β} {B : β} {u : List α} {S₀ : Finset α} {x : α}
    (hx : x ∈ seedFilt f w B u S₀) :
    x ∈ u ∧ x ∉ S₀ ∧ modularSum w S₀ + w x ≤ B ∧ 3 * (f (insert x S₀) - f S₀) ≤ f S₀ := by
  simp only [seedFilt, seedCand, List.mem_filter, decide_eq_true_eq] at hx
  exact ⟨hx.1.1.1, hx.1.1.2, hx.1.2, hx.2⟩

private theorem subset_of_mem_sublistsLen_toFinset {k : ℕ} {u : List α} {S : Finset α}
    (hS : S ∈ (u.sublistsLen k).map List.toFinset) : S ⊆ u.toFinset :=
  let ⟨_, hl, h⟩ := List.mem_map.mp hS
  h ▸ fun _ hx =>
    List.mem_toFinset.mpr ((List.mem_sublistsLen.mp hl).1.subset (List.mem_toFinset.mp hx))

private theorem card_of_mem_sublistsLen_toFinset {k : ℕ} {u : List α} (hu : u.Nodup) {S : Finset α}
    (hS : S ∈ (u.sublistsLen k).map List.toFinset) : S.card = k := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hS
  obtain ⟨hsub, hlen⟩ := List.mem_sublistsLen.mp hl
  rw [List.toFinset_card_of_nodup (hu.sublist hsub), hlen]

private theorem mem_sublistsLen_toFinset_of_subset {k : ℕ} {u : List α} (hu : u.Nodup)
    {S : Finset α} (hsub : S ⊆ u.toFinset) (hcard : S.card = k) :
    S ∈ (u.sublistsLen k).map List.toFinset := by
  have hlS : (u.filter (· ∈ S)).toFinset = S := Finset.ext fun x => by
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hx => ⟨List.mem_toFinset.mp (hsub hx), hx⟩⟩
  exact List.mem_map.mpr ⟨u.filter (· ∈ S), List.mem_sublistsLen.mpr
    ⟨List.filter_sublist, by rw [← List.toFinset_card_of_nodup (hu.filter _), hlS, hcard]⟩, hlS⟩

private theorem mem_smallSeeds_of_subset {β : Type*} [AddCommMonoid β] [LE β] [DecidableLE β]
    {w : α → β} {B : β} {u : List α} (hu : u.Nodup) {S : Finset α}
    (hsub : S ⊆ u.toFinset) (h1 : 1 ≤ S.card) (h2 : S.card ≤ 2) (hfeas : modularSum w S ≤ B) :
    S ∈ smallSeeds w B u :=
  List.mem_filter.mpr ⟨(Nat.le_succ_iff.mp h2).elim
    (fun h => List.mem_append_left _ (mem_sublistsLen_toFinset_of_subset hu hsub (by omega)))
    (fun h => List.mem_append_right _ (mem_sublistsLen_toFinset_of_subset hu hsub h)),
    decide_eq_true hfeas⟩

private theorem mem_tripleSeeds_of_subset {β : Type*} [AddCommMonoid β] [LE β] [DecidableLE β]
    {w : α → β} {B : β} {u : List α} (hu : u.Nodup) {S₀ : Finset α}
    (hsub : S₀ ⊆ u.toFinset) (hcard : S₀.card = 3) (hfeas : modularSum w S₀ ≤ B) :
    S₀ ∈ tripleSeeds w B u :=
  List.mem_filter.mpr ⟨mem_sublistsLen_toFinset_of_subset hu hsub hcard, decide_eq_true hfeas⟩

end ScanAndSublists

/-! ## Weight congruence and monadic bridges -/

section Bridges

private theorem readWeights_eq_of_mem {α β : Type*} [DecidableEq α] [Zero β]
    (w : α → β) : ∀ {u : List α} {x : α}, x ∈ u → readWeights w u x = w x
  | [], _, hx => nomatch hx
  | _ :: _, _, hx => by
    simp only [readWeights]
    split_ifs with hxa
    · exact hxa ▸ rfl
    · exact readWeights_eq_of_mem w ((List.mem_cons.mp hx).resolve_left hxa)

private theorem filter_modularSum_congr_weight {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    [LE β] [DecidableLE β] {w₁ w₂ : α → β} {B : β} {u : List α} {L : List (Finset α)}
    (hu : ∀ x ∈ u, w₁ x = w₂ x) (hL : ∀ S ∈ L, S ⊆ u.toFinset) :
    L.filter (fun S => modularSum w₁ S ≤ B) = L.filter (fun S => modularSum w₂ S ≤ B) :=
  List.filter_congr fun S hS => by
    rw [show modularSum w₁ S = modularSum w₂ S from
      Finset.sum_congr rfl fun x hx => hu x (List.mem_toFinset.mp (hL S hS hx))]

private theorem densityGreedyLoop_congr_weight {α β : Type*} [DecidableEq α]
    [Field β] [LinearOrder β]
    (f : Finset α → β) {w₁ w₂ : α → β} (B : β) :
    ∀ (fuel : ℕ) (S : Finset α) (valS wS : β) (rem : List α),
      (∀ x ∈ rem, w₁ x = w₂ x) →
      densityGreedyLoop f w₁ B fuel S valS wS rem =
        densityGreedyLoop f w₂ B fuel S valS wS rem
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, [], _ => rfl
  | fuel + 1, S, valS, wS, c₀ :: cs, hrem => by
    have hscan : bestDensity f w₁ S valS c₀ cs = bestDensity f w₂ S valS c₀ cs :=
      scanMax_congr c₀ (f (insert c₀ S)) cs (fun _ _ => rfl) (by rw [hrem c₀ List.mem_cons_self])
        (fun x hx => by rw [hrem x (List.mem_cons_of_mem c₀ hx)])
    simp only [densityGreedyLoop, ← hscan, hrem _ (bestDensity_spec f w₁ S valS c₀ cs).1]
    split_ifs <;> exact densityGreedyLoop_congr_weight f B fuel _ _ _ _
      fun x hx => hrem x (List.mem_filter.mp hx).1

private theorem tripleSeedStep_congr_weight {α β : Type*} [DecidableEq α]
    [Field β] [LinearOrder β] (f : Finset α → β) {w₁ w₂ : α → β} (B : β) (u : List α)
    {S₀ : Finset α} (hu : ∀ x ∈ u, w₁ x = w₂ x) (hS₀ : S₀ ⊆ u.toFinset) :
    tripleSeedStep f w₁ B u S₀ = tripleSeedStep f w₂ B u S₀ := by
  have hw₀ : modularSum w₁ S₀ = modularSum w₂ S₀ :=
    Finset.sum_congr rfl fun x hx => hu x (List.mem_toFinset.mp (hS₀ hx))
  have hcand : seedCand w₁ B u S₀ = seedCand w₂ B u S₀ :=
    List.filter_congr fun x hx => by rw [hw₀, hu x (List.mem_filter.mp hx).1]
  simp only [tripleSeedStep, seedFilt, hcand, hw₀]
  exact densityGreedyLoop_congr_weight f B _ S₀ (f S₀) (modularSum w₂ S₀) _
    fun x hx => hu x (mem_seedFilt hx).1

section MonadicBridges

private theorem readWeightsM_pure {α β : Type} {m : Type → Type*} [Monad m] [LawfulMonad m]
    [DecidableEq α] [Zero β] (w : α → β) : ∀ (u : List α),
      readWeightsM (fun x => (pure (w x) : m β)) u = pure (readWeights w u)
  | [] => rfl
  | x :: xs => by simp [readWeightsM, readWeights, readWeightsM_pure w xs]

private theorem map_readWeightsM {α β : Type} {m n : Type → Type*} [Monad m] [Monad n]
    [DecidableEq α] [Zero β] {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (getWeight : α → m β) : ∀ (u : List α),
      φ (readWeightsM getWeight u) = readWeightsM (fun x => φ (getWeight x)) u
  | [] => hφ.map_pure _
  | x :: xs => by
    simp only [readWeightsM, hφ.map_bind, hφ.map_pure, map_readWeightsM hφ getWeight xs]

private theorem evalPairM_pure {ι α β : Type} {m : Type → Type*} [Monad m] [LawfulMonad m]
    (f : Finset α → β) (toSet : ι → Finset α) (x : ι) :
    evalPairM (fun T => (pure (f T) : m β)) toSet x = pure (x, f (toSet x)) := by
  simp [evalPairM]

private theorem map_evalPairM {ι α β : Type} {m n : Type → Type*} [Monad m] [Monad n]
    {φ : {δ : Type} → m δ → n δ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m β) (toSet : ι → Finset α) (x : ι) :
    φ (evalPairM evalSet toSet x) = evalPairM (fun T => φ (evalSet T)) toSet x := by
  simp only [evalPairM, hφ.map_bind, hφ.map_pure]

private theorem scanMaxM_pure {ι γ β : Type} {m : Type → Type*} [Monad m] [LawfulMonad m]
    [LT β] [DecidableLT β] {stepM : ι → m (γ × β)} {step : ι → γ × β}
    (hstep : ∀ x, stepM x = pure (step x)) (score : γ → β → β) :
    ∀ (best : γ) (bestVal : β) (xs : List ι),
      scanMaxM stepM score best bestVal xs = pure (scanMax step score best bestVal xs)
  | _, _, [] => rfl
  | _, _, _ :: xs => by
    simp only [scanMaxM, scanMax, hstep, pure_bind]
    split_ifs <;> exact scanMaxM_pure hstep score _ _ xs

private theorem map_scanMaxM {ι γ β : Type} {m n : Type → Type*} [Monad m] [Monad n]
    [LT β] [DecidableLT β] {φ : {δ : Type} → m δ → n δ} (hφ : IsMonadHom m n φ)
    (step : ι → m (γ × β)) (score : γ → β → β) :
    ∀ (best : γ) (bestVal : β) (xs : List ι),
      φ (scanMaxM step score best bestVal xs) =
        scanMaxM (fun x => φ (step x)) score best bestVal xs
  | _, _, [] => hφ.map_pure _
  | _, _, _ :: xs => by
    simp only [scanMaxM, hφ.map_bind]
    congr 1 with p : 1
    split_ifs <;> exact map_scanMaxM hφ step score _ _ xs

variable {α β : Type} [DecidableEq α] [Field β] [LinearOrder β]
  {m n : Type → Type*} [Monad m] [Monad n]

private theorem densityGreedyLoopM_pure [LawfulMonad m] (f : Finset α → β) (w : α → β)
    (B : β) : ∀ (fuel : ℕ) (S : Finset α) (valS wS : β) (rem : List α),
      densityGreedyLoopM (fun T => (pure (f T) : m β)) w B fuel S valS wS rem =
        pure (densityGreedyLoop f w B fuel S valS wS rem)
  | 0, _, _, _, _ => rfl
  | _ + 1, _, _, _, [] => rfl
  | fuel + 1, S, _, _, _ :: _ => by
    simp only [densityGreedyLoopM, densityGreedyLoop, bestDensity, pure_bind,
      scanMaxM_pure (evalPairM_pure (m := m) f (insert · S))]
    split_ifs <;> exact densityGreedyLoopM_pure f w B fuel _ _ _ _

private theorem filterByGainM_pure [LawfulMonad m] (f : Finset α → β)
    (S₀ : Finset α) (v₀ : β) : ∀ (cs : List α),
      filterByGainM (fun T => (pure (f T) : m β)) S₀ v₀ cs =
        pure (cs.filter (fun x => 3 * (f (insert x S₀) - v₀) ≤ v₀))
  | [] => rfl
  | x :: xs => by
    simp only [filterByGainM, List.filter_cons, pure_bind, filterByGainM_pure f S₀ v₀ xs]
    by_cases h : 3 * (f (insert x S₀) - v₀) ≤ v₀ <;> simp [h]

private theorem tripleSeedStepM_pure [LawfulMonad m] (f : Finset α → β) (w : α → β)
    (B : β) (u : List α) (S₀ : Finset α) :
    tripleSeedStepM (fun T => (pure (f T) : m β)) w B u S₀ =
      pure (tripleSeedStep f w B u S₀) := by
  simp only [tripleSeedStepM, tripleSeedStep, pure_bind, filterByGainM_pure,
    densityGreedyLoopM_pure]

@[simp] theorem knapsackGreedyM_pure [LawfulMonad m]
    (f : Finset α → β) (w : α → β) (B : β) (xs : List α) :
    knapsackGreedyM (fun T => (pure (f T) : m β)) (fun x => pure (w x)) B xs =
      pure (knapsackGreedy f w B xs) := by
  simp only [knapsackGreedyM, knapsackGreedyBodyM, knapsackGreedy, readWeightsM_pure, pure_bind]
  rw [List.filter_congr fun x hx => by rw [readWeights_eq_of_mem w hx]]
  cases h : xs.eraseDups.filter (fun x => w x ≤ B) with
  | nil => rfl
  | cons c₀ cs =>
    simp only [pure_bind, scanMaxM_pure (evalPairM_pure (m := m) f id), id, densityGreedyLoopM_pure]
    rw [densityGreedyLoop_congr_weight f B (c₀ :: cs).length ∅ (f ∅) 0 (c₀ :: cs)
      (w₁ := readWeights w xs.eraseDups) (w₂ := w) fun x hx =>
        readWeights_eq_of_mem w (List.mem_filter.mp (h ▸ hx)).1]

@[simp] theorem idRun_knapsackGreedyM
    (evalSet : Finset α → Id β) (getWeight : α → Id β) (B : β) (xs : List α) :
    Id.run (knapsackGreedyM evalSet getWeight B xs) =
      knapsackGreedy (fun T => Id.run (evalSet T)) (fun x => Id.run (getWeight x)) B xs :=
  knapsackGreedyM_pure (m := Id) (fun T => Id.run (evalSet T)) (fun x => Id.run (getWeight x)) B xs

@[simp] theorem sviridenkoGreedyM_pure [LawfulMonad m]
    (f : Finset α → β) (w : α → β) (B : β) (xs : List α) :
    sviridenkoGreedyM (fun T => (pure (f T) : m β)) (fun x => pure (w x)) B xs =
      pure (sviridenkoGreedy f w B xs) := by
  simp only [sviridenkoGreedyM, sviridenkoGreedyBodyM, sviridenkoGreedy, readWeightsM_pure,
    pure_bind, smallSeeds, tripleSeeds]
  set u := xs.eraseDups
  have hu : ∀ x ∈ u, readWeights w u x = w x := fun _ => readWeights_eq_of_mem w
  rw [filter_modularSum_congr_weight hu fun _ hS => (List.mem_append.mp hS).elim
        subset_of_mem_sublistsLen_toFinset subset_of_mem_sublistsLen_toFinset,
      filter_modularSum_congr_weight hu fun _ => subset_of_mem_sublistsLen_toFinset]
  split_ifs
  · rfl
  · simp only [pure_bind, scanMaxM_pure (evalPairM_pure (m := m) f id), id,
      scanMaxM_pure (tripleSeedStepM_pure (m := m) f (readWeights w u) B u)]
    rw [scanMax_congr _ _ _ (fun S₀ hS₀ => tripleSeedStep_congr_weight f B u hu
      (subset_of_mem_sublistsLen_toFinset (List.mem_filter.mp hS₀).1)) rfl (fun _ _ => rfl)]

@[simp] theorem idRun_sviridenkoGreedyM
    (evalSet : Finset α → Id β) (getWeight : α → Id β) (B : β) (xs : List α) :
    Id.run (sviridenkoGreedyM evalSet getWeight B xs) =
      sviridenkoGreedy (fun T => Id.run (evalSet T)) (fun x => Id.run (getWeight x)) B xs :=
  sviridenkoGreedyM_pure (m := Id) (fun T => Id.run (evalSet T))
    (fun x => Id.run (getWeight x)) B xs

private theorem map_densityGreedyLoopM {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m β) (w : α → β) (B : β) :
    ∀ (fuel : ℕ) (S : Finset α) (valS wS : β) (rem : List α),
      φ (densityGreedyLoopM evalSet w B fuel S valS wS rem) =
        densityGreedyLoopM (fun T => φ (evalSet T)) w B fuel S valS wS rem
  | 0, _, _, _, _ => hφ.map_pure _
  | _ + 1, _, _, _, [] => hφ.map_pure _
  | fuel + 1, _, _, _, _ :: _ => by
    simp only [densityGreedyLoopM, hφ.map_bind, map_scanMaxM hφ, map_evalPairM hφ]
    congr 1 with v₀ : 1
    congr 1 with p : 1
    split_ifs <;> exact map_densityGreedyLoopM hφ evalSet w B fuel _ _ _ _

private theorem map_filterByGainM {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m β) (S₀ : Finset α) (v₀ : β) : ∀ (cs : List α),
      φ (filterByGainM evalSet S₀ v₀ cs) = filterByGainM (fun T => φ (evalSet T)) S₀ v₀ cs
  | [] => hφ.map_pure _
  | _ :: xs => by
    simp only [filterByGainM, hφ.map_bind, map_filterByGainM hφ evalSet S₀ v₀ xs]
    congr 1 with vx : 1
    congr 1 with rest : 1
    split_ifs <;> exact hφ.map_pure _

private theorem map_tripleSeedStepM {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m β) (w : α → β) (B : β) (u : List α) (S₀ : Finset α) :
    φ (tripleSeedStepM evalSet w B u S₀) =
      tripleSeedStepM (fun T => φ (evalSet T)) w B u S₀ := by
  simp only [tripleSeedStepM, hφ.map_bind, map_filterByGainM hφ, map_densityGreedyLoopM hφ]

private theorem map_knapsackGreedyBodyM {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m β) (w : α → β) (B : β) (u : List α) :
    φ (knapsackGreedyBodyM evalSet w B u) =
      knapsackGreedyBodyM (fun T => φ (evalSet T)) w B u := by
  unfold knapsackGreedyBodyM
  cases u.filter (fun x => w x ≤ B) with
  | nil => exact hφ.map_pure _
  | cons _ _ =>
    simp only [hφ.map_bind, hφ.map_pure, map_scanMaxM hφ, map_evalPairM hφ,
      map_densityGreedyLoopM hφ]

private theorem map_sviridenkoGreedyBodyM {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m β) (w : α → β) (B : β) (u : List α) :
    φ (sviridenkoGreedyBodyM evalSet w B u) =
      sviridenkoGreedyBodyM (fun T => φ (evalSet T)) w B u := by
  simp only [sviridenkoGreedyBodyM]
  split_ifs
  · exact hφ.map_pure _
  · simp only [hφ.map_bind, hφ.map_pure, map_scanMaxM hφ, map_evalPairM hφ, map_tripleSeedStepM hφ]

@[grind .]
theorem _root_.Cslib.IsMonadHom.map_knapsackGreedyM
    {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m β) (getWeight : α → m β) (B : β) (xs : List α) :
    φ (knapsackGreedyM evalSet getWeight B xs) =
      knapsackGreedyM (fun T => φ (evalSet T)) (fun x => φ (getWeight x)) B xs := by
  simp only [knapsackGreedyM, hφ.map_bind, map_readWeightsM hφ, map_knapsackGreedyBodyM hφ]

@[grind .]
theorem _root_.Cslib.IsMonadHom.map_sviridenkoGreedyM
    {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m β) (getWeight : α → m β) (B : β) (xs : List α) :
    φ (sviridenkoGreedyM evalSet getWeight B xs) =
      sviridenkoGreedyM (fun T => φ (evalSet T)) (fun x => φ (getWeight x)) B xs := by
  simp only [sviridenkoGreedyM, hφ.map_bind, map_readWeightsM hφ, map_sviridenkoGreedyBodyM hφ]

end MonadicBridges

end Bridges

/-! ## Loop invariants and knapsack feasibility -/

section Feasibility

variable {α β : Type*} [DecidableEq α] [Field β] [LinearOrder β]

/-- Combined subset, value-cache, and budget-feasibility invariant of `densityGreedyLoop`. -/
private theorem densityGreedyLoop_spec (f : Finset α → β) (w : α → β) (B : β) :
    ∀ (fuel : ℕ) {S : Finset α} {valS wS : β} {rem : List α},
      S ⊆ (densityGreedyLoop f w B fuel S valS wS rem).1 ∧
      (densityGreedyLoop f w B fuel S valS wS rem).1 ⊆ S ∪ rem.toFinset ∧
      (valS = f S → (densityGreedyLoop f w B fuel S valS wS rem).2 =
        f (densityGreedyLoop f w B fuel S valS wS rem).1) ∧
      (wS = modularSum w S → wS ≤ B → (∀ x ∈ rem, x ∉ S) →
        modularSum w (densityGreedyLoop f w B fuel S valS wS rem).1 ≤ B)
  | 0, _, _, _, _ => ⟨Finset.Subset.refl _, Finset.subset_union_left, id, fun hw hf _ => hw ▸ hf⟩
  | _ + 1, _, _, _, [] =>
    ⟨Finset.Subset.refl _, Finset.subset_union_left, id, fun hw hf _ => hw ▸ hf⟩
  | fuel + 1, S, valS, wS, c₀ :: cs => by
    simp only [densityGreedyLoop]
    set p := bestDensity f w S valS c₀ cs
    obtain ⟨hp_mem, hp_val, _⟩ := bestDensity_spec f w S valS c₀ cs
    have hrem'_sub : ((c₀ :: cs).filter (· ≠ p.1)).toFinset ⊆ (c₀ :: cs).toFinset := fun _ hx =>
      List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hx)).1
    split_ifs with hfit
    · obtain ⟨hsub1, hsub2, hval, hfeas⟩ := densityGreedyLoop_spec f w B fuel
        (S := insert p.1 S) (valS := p.2) (wS := wS + w p.1) (rem := (c₀ :: cs).filter (· ≠ p.1))
      exact ⟨(Finset.subset_insert p.1 S).trans hsub1, hsub2.trans (Finset.union_subset
          (Finset.insert_subset (Finset.mem_union_right _ (List.mem_toFinset.mpr hp_mem))
            Finset.subset_union_left) (hrem'_sub.trans Finset.subset_union_right)),
        fun _ => hval hp_val, fun hw _ hdisj =>
          hfeas (hw ▸ (modularSum_insert_of_notMem w (hdisj p.1 hp_mem)).symm) hfit
            (disj_filter_ne_insert hdisj)⟩
    · obtain ⟨hsub1, hsub2, hval, hfeas⟩ := densityGreedyLoop_spec f w B fuel
        (S := S) (valS := valS) (wS := wS) (rem := (c₀ :: cs).filter (· ≠ p.1))
      exact ⟨hsub1, hsub2.trans (Finset.union_subset_union_right hrem'_sub), hval,
        fun hw hf hdisj => hfeas hw hf fun x hx => hdisj x (List.mem_filter.mp hx).1⟩

/-- Shared specification of `knapsackGreedy` covering subset containment, budget feasibility,
singletons, and the density greedy branch. -/
private theorem knapsackGreedy_spec (f : Finset α → β) (w : α → β) (B : β) (xs : List α) :
    let out := knapsackGreedy f w B xs
    let feas := xs.eraseDups.filter (fun x => w x ≤ B)
    out ⊆ xs.toFinset ∧
    (0 ≤ B → modularSum w out ≤ B) ∧
    (∀ x ∈ feas, f {x} ≤ f out) ∧
    (feas ≠ [] → f (densityGreedyLoop f w B feas.length ∅ (f ∅) 0 feas).1 ≤ f out) := by
  simp only [knapsackGreedy]
  rw [← List.toFinset_eraseDups xs]
  cases h : xs.eraseDups.filter (fun x => w x ≤ B) with
  | nil =>
    exact ⟨Finset.empty_subset _, fun hB => by simpa [modularSum] using hB,
      (fun _ hx => nomatch hx), fun hne => (hne rfl).elim⟩
  | cons c₀ cs =>
    dsimp only
    have hfeas : ∀ x ∈ c₀ :: cs, x ∈ xs.eraseDups.toFinset ∧ w x ≤ B := fun x hx =>
      let ⟨hxu, hwx⟩ := List.mem_filter.mp (h ▸ hx)
      ⟨List.mem_toFinset.mpr hxu, of_decide_eq_true hwx⟩
    have hpt : ∀ x ∈ c₀ :: cs, ({x} : Finset α) ⊆ xs.eraseDups.toFinset ∧
        modularSum w ({x} : Finset α) ≤ B ∧ f {x} = f {x} := fun x hx =>
      ⟨Finset.singleton_subset_iff.mpr (hfeas x hx).1,
        by simpa [modularSum] using (hfeas x hx).2, rfl⟩
    set sing := scanMax (fun S => (S, f S)) (fun _ v => v) {c₀} (f {c₀}) (cs.map ({·}))
    obtain ⟨hs_sub, hs_feas, hs_val⟩ : sing.1 ⊆ xs.eraseDups.toFinset ∧ modularSum w sing.1 ≤ B ∧
        sing.2 = f sing.1 :=
      scanMax_inv (fun p => p.1 ⊆ xs.eraseDups.toFinset ∧ modularSum w p.1 ≤ B ∧ p.2 = f p.1)
        (hpt c₀ List.mem_cons_self) fun _ hS =>
          let ⟨x, hx, hEq⟩ := List.mem_map.mp hS
          hEq ▸ hpt x (List.mem_cons_of_mem c₀ hx)
    obtain ⟨_, hgrd_sub, hgrd_val, hgrd_feas⟩ :=
      densityGreedyLoop_spec f w B (c₀ :: cs).length (S := ∅) (valS := f ∅) (wS := 0)
        (rem := c₀ :: cs)
    have hsing_ge : ∀ x ∈ c₀ :: cs, f {x} ≤ sing.2 := fun x hx =>
      mem_cons_le_scanMax f (fun _ v => v) {c₀} (cs.map ({·})) {x}
        (by simpa only [List.map_cons] using List.mem_map_of_mem (f := ({·})) hx)
    split_ifs with hlt
    · exact ⟨hgrd_sub.trans (Finset.union_subset (Finset.empty_subset _) fun x hx =>
          (hfeas x (List.mem_toFinset.mp hx)).1),
        fun hB => hgrd_feas (by simp) hB fun _ _ => Finset.notMem_empty _,
        fun x hx => (hsing_ge x hx).trans (hgrd_val rfl ▸ hlt.le), fun _ => le_rfl⟩
    · exact ⟨hs_sub, fun _ => hs_feas, fun x hx => hs_val ▸ hsing_ge x hx,
        fun _ => hs_val ▸ hgrd_val rfl ▸ not_lt.mp hlt⟩

/-- Shared specification of `sviridenkoGreedy` covering feasibility, `≤ 2`-element subsets, and
size-`3` greedy extensions. -/
private theorem sviridenkoGreedy_spec (f : Finset α → β) (w : α → β) (B : β) (xs : List α) :
    let u := xs.eraseDups
    let out := sviridenkoGreedy f w B xs
    out ⊆ xs.toFinset ∧
    (0 ≤ B → modularSum w out ≤ B) ∧
    (∀ S : Finset α, S ⊆ xs.toFinset → S.card ≤ 2 → modularSum w S ≤ B → f S ≤ f out) ∧
    (∀ S₀ : Finset α, S₀ ⊆ xs.toFinset → S₀.card = 3 → modularSum w S₀ ≤ B →
      f (tripleSeedStep f w B u S₀).1 ≤ f out) := by
  simp only [sviridenkoGreedy]
  rw [← List.toFinset_eraseDups xs]
  set u := xs.eraseDups
  have hu_nodup : u.Nodup := List.nodup_eraseDups (l := xs)
  split_ifs with hempty
  · obtain ⟨hsmall_e, htriples_e⟩ := Bool.and_eq_true_iff.mp hempty
    rw [List.isEmpty_iff] at hsmall_e htriples_e
    exact ⟨Finset.empty_subset _, fun hB => by simpa [modularSum] using hB,
      fun S hS_sub hS_card hS_feas => if h0 : S.card = 0 then (Finset.card_eq_zero.mp h0) ▸ le_rfl
        else absurd (mem_smallSeeds_of_subset hu_nodup hS_sub (Nat.pos_of_ne_zero h0) hS_card
          hS_feas) (hsmall_e ▸ List.not_mem_nil),
      fun S₀ hS₀_sub hS₀_card hS₀_feas => absurd (mem_tripleSeeds_of_subset hu_nodup hS₀_sub
        hS₀_card hS₀_feas) (htriples_e ▸ List.not_mem_nil)⟩
  · let P (p : Finset α × β) : Prop :=
      p.1 ⊆ u.toFinset ∧ (0 ≤ B → modularSum w p.1 ≤ B) ∧ p.2 = f p.1
    set best1 := scanMax (fun S => (S, f S)) (fun _ v => v) ∅ (f ∅) (smallSeeds w B u)
    have htr_val (S₀ : Finset α) :
        (tripleSeedStep f w B u S₀).2 = f (tripleSeedStep f w B u S₀).1 :=
      (densityGreedyLoop_spec f w B (seedFilt f w B u S₀).length).2.2.1 rfl
    have hb1_inv : P best1 := scanMax_inv P
      ⟨Finset.empty_subset _, fun hB => by simpa [modularSum] using hB, rfl⟩
      fun _ hS => ⟨(List.mem_append.mp (List.mem_filter.mp hS).1).elim
        subset_of_mem_sublistsLen_toFinset subset_of_mem_sublistsLen_toFinset,
        fun _ => of_decide_eq_true (List.mem_filter.mp hS).2, rfl⟩
    set res := scanMax (tripleSeedStep f w B u) (fun _ v => v) best1.1 best1.2 (tripleSeeds w B u)
    have hres_inv : P res := scanMax_inv P hb1_inv fun S₀ hS₀ =>
      let ⟨_, hp_sub, _, hp_feas⟩ :=
        densityGreedyLoop_spec f w B (seedFilt f w B u S₀).length (S := S₀) (valS := f S₀)
          (wS := modularSum w S₀) (rem := seedFilt f w B u S₀)
      ⟨hp_sub.trans (Finset.union_subset
          (subset_of_mem_sublistsLen_toFinset (List.mem_filter.mp hS₀).1)
          fun _ hx => List.mem_toFinset.mpr (mem_seedFilt (List.mem_toFinset.mp hx)).1),
        fun _ => hp_feas rfl (of_decide_eq_true (List.mem_filter.mp hS₀).2)
          fun _ hx => (mem_seedFilt hx).2.1,
        htr_val S₀⟩
    obtain ⟨hb1_le, htr_le⟩ := scanMax_le (tripleSeedStep f w B u) (fun _ v => v)
      best1.1 best1.2 (tripleSeeds w B u)
    exact ⟨hres_inv.1, hres_inv.2.1, fun S hS_sub hS_card hS_feas => hres_inv.2.2 ▸
        (mem_cons_le_scanMax f (fun _ v => v) ∅ (smallSeeds w B u) S
          (if h0 : S.card = 0 then (Finset.card_eq_zero.mp h0) ▸ List.mem_cons_self
          else List.mem_cons_of_mem ∅ (mem_smallSeeds_of_subset hu_nodup hS_sub
            (Nat.pos_of_ne_zero h0) hS_card hS_feas))).trans hb1_le,
      fun S₀ hS₀_sub hS₀_card hS₀_feas => hres_inv.2.2 ▸ htr_val S₀ ▸
        htr_le S₀ (mem_tripleSeeds_of_subset hu_nodup hS₀_sub hS₀_card hS₀_feas)⟩

/-- The output of `knapsackGreedy` is a subset of the ground list `xs`. -/
theorem knapsackGreedy_subset_toFinset (f : Finset α → β) (w : α → β) (B : β) (xs : List α) :
    knapsackGreedy f w B xs ⊆ xs.toFinset :=
  (knapsackGreedy_spec f w B xs).1

/-- The output of `knapsackGreedy` satisfies the knapsack budget `modularSum w S ≤ B`. -/
theorem modularSum_knapsackGreedy_le (f : Finset α → β) (w : α → β) {B : β} (hB : 0 ≤ B)
    (xs : List α) : modularSum w (knapsackGreedy f w B xs) ≤ B :=
  (knapsackGreedy_spec f w B xs).2.1 hB

/-- The output of `sviridenkoGreedy` is a subset of the ground list `xs`. -/
theorem sviridenkoGreedy_subset_toFinset (f : Finset α → β) (w : α → β) (B : β) (xs : List α) :
    sviridenkoGreedy f w B xs ⊆ xs.toFinset :=
  (sviridenkoGreedy_spec f w B xs).1

/-- The output of `sviridenkoGreedy` satisfies the knapsack budget `modularSum w S ≤ B`. -/
theorem modularSum_sviridenkoGreedy_le (f : Finset α → β) (w : α → β) {B : β} (hB : 0 ≤ B)
    (xs : List α) : modularSum w (sviridenkoGreedy f w B xs) ≤ B :=
  (sviridenkoGreedy_spec f w B xs).2.1 hB

end Feasibility

/-! ## Master density-greedy analysis and approximation guarantees -/

section Approximation

variable {α : Type*} [DecidableEq α]

private theorem length_filter_ne_of_nodup {rem : List α} (hnodup : rem.Nodup)
    {e : α} (he : e ∈ rem) : (rem.filter (· ≠ e)).length = rem.length - 1 := by
  have hfin : (rem.filter (· ≠ e)).toFinset = rem.toFinset.erase e :=
    Finset.ext fun _ => by simp [and_comm]
  rw [← List.toFinset_card_of_nodup (hnodup.filter _), hfin,
    Finset.card_erase_of_mem (List.mem_toFinset.mpr he), List.toFinset_card_of_nodup hnodup]

/-- Single-step density contraction: if `best` maximizes `(f (insert c S) - f S) / w c` over `rem`
and `OPT \ S ⊆ rem.toFinset`, then `f OPT - f (insert best S) ≤ (1 - w best / B') * (f OPT - f S)`.
-/
private theorem sub_insert_le_one_sub_div_mul
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f)
    {w : α → ℝ} {S OPT : Finset α} {B' : ℝ} (hB' : 0 < B')
    {best : α} (hw_best : 0 < w best)
    (hw_opt : ∀ x ∈ OPT \ S, 0 < w x)
    (hmax : ∀ x ∈ OPT \ S, (f (insert x S) - f S) / w x ≤ (f (insert best S) - f S) / w best)
    (hsum_le : modularSum w (OPT \ S) ≤ B') :
    f OPT - f (insert best S) ≤ (1 - w best / B') * (f OPT - f S) := by
  have hgain_nn : 0 ≤ f (insert best S) - f S := sub_nonneg.mpr (hmono (Finset.subset_insert _ _))
  have h1 : f OPT - f S ≤ modularSum w (OPT \ S) * ((f (insert best S) - f S) / w best) := by
    rw [modularSum, Finset.sum_mul]
    refine (hf.sub_le_sum_marginalGain_of_monotone hmono S OPT).trans
      (Finset.sum_le_sum fun x hx => ?_)
    have hle := (div_le_iff₀ (hw_opt x hx)).mp (hmax x hx)
    simp only [marginalGain]
    linarith
  have hmul := mul_le_mul_of_nonneg_left
    (h1.trans (mul_le_mul_of_nonneg_right hsum_le (div_nonneg hgain_nn hw_best.le)))
    (div_nonneg hw_best.le hB'.le)
  have hrhs : w best / B' * (B' * ((f (insert best S) - f S) / w best)) =
      f (insert best S) - f S := by field_simp [hB'.ne', hw_best.ne']
  linarith

/-- Inductive exponential-invariant proof for `densityGreedyLoop`: either the output beats `f OPT`,
or the first rejected element `e* ∈ rem` satisfies
`(1 - exp (-1)) * f OPT + exp (-1) * f S₀ ≤ f S_final + marginalGain f S₀ e*`. -/
private theorem densityGreedyLoop_master
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f)
    {w : α → ℝ} {B : ℝ} {S₀ OPT : Finset α}
    (hS₀_sub : S₀ ⊆ OPT) (hOPT_feas : modularSum w OPT ≤ B)
    (hw_opt : ∀ x ∈ OPT \ S₀, 0 < w x) :
    ∀ (fuel : ℕ) (S : Finset α) (rem : List α),
      fuel = rem.length → rem.Nodup → S₀ ⊆ S →
      (∀ x ∈ rem, x ∉ S) → (∀ x ∈ rem, 0 < w x) → OPT \ S ⊆ rem.toFinset →
      f OPT - f S ≤
        Real.exp (-(modularSum w S - modularSum w S₀) / (B - modularSum w S₀)) *
          (f OPT - f S₀) →
      f OPT ≤ f (densityGreedyLoop f w B fuel S (f S) (modularSum w S) rem).1 ∨
        ∃ e ∈ rem,
          (1 - Real.exp (-1)) * f OPT + Real.exp (-1) * f S₀ ≤
            f (densityGreedyLoop f w B fuel S (f S) (modularSum w S) rem).1 +
              marginalGain f S₀ e
  | 0, _, [], _, _, _, _, _, hOPT_rem, _ => Or.inl <| by
      simpa [densityGreedyLoop] using hmono (Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.subset_empty.mp (by simpa using hOPT_rem)))
  | 0, _, _ :: _, hfuel, _, _, _, _, _, _ => nomatch hfuel
  | _ + 1, _, [], hfuel, _, _, _, _, _, _ => nomatch hfuel
  | fuel + 1, S, c₀ :: cs, hfuel, hnodup, hS₀S, hdisj, hw_rem, hOPT_rem, hinv => by
    by_cases hdone : f OPT ≤ f S
    · exact Or.inl (hdone.trans (hmono (densityGreedyLoop_spec f w B (fuel + 1)).1))
    · push Not at hdone
      simp only [densityGreedyLoop]
      obtain ⟨hp_mem, hp_val, hp_max⟩ := bestDensity_spec f w S (f S) c₀ cs
      set p := bestDensity f w S (f S) c₀ cs
      set B' := B - modularSum w S₀
      have hsdiff_sub : OPT \ S ⊆ OPT \ S₀ := Finset.sdiff_subset_sdiff Finset.Subset.rfl hS₀S
      have hsum_le : modularSum w (OPT \ S) ≤ B' := by
        simp only [B', modularSum] at hOPT_feas ⊢
        linarith [Finset.sum_sdiff (f := w) hS₀_sub,
          Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub fun x hx _ => (hw_opt x hx).le]
      obtain ⟨x₀, hx₀⟩ : (OPT \ S).Nonempty := Finset.nonempty_of_ne_empty fun h =>
        hdone.not_ge (hmono (Finset.sdiff_eq_empty_iff_subset.mp h))
      have hB' : 0 < B' :=
        (hw_opt x₀ (hsdiff_sub hx₀)).trans_le
          ((Finset.single_le_sum (fun x hx => (hw_opt x (hsdiff_sub hx)).le) hx₀).trans hsum_le)
      have hstep := sub_insert_le_one_sub_div_mul hf hmono hB' (hw_rem p.1 hp_mem)
        (fun x hx => hw_opt x (hsdiff_sub hx))
        (fun x hx => hp_val ▸ hp_max x (List.mem_toFinset.mp (hOPT_rem hx))) hsum_le
      have hexp_step : f OPT - f (insert p.1 S) ≤
          Real.exp (-(modularSum w S + w p.1 - modularSum w S₀) / B') * (f OPT - f S₀) :=
        hstep.trans <| (mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg _)
          (sub_nonneg.mpr hdone.le)).trans <| (mul_le_mul_of_nonneg_left hinv
          (Real.exp_pos _).le).trans_eq <| by
            rw [← mul_assoc, ← Real.exp_add]
            exact congrArg (Real.exp · * _) (by ring)
      split_ifs with hfit
      · have hw_ins := modularSum_insert_of_notMem w (hdisj p.1 hp_mem)
        have hlen' : fuel = ((c₀ :: cs).filter (· ≠ p.1)).length := by
          rw [length_filter_ne_of_nodup hnodup hp_mem, List.length_cons] at *
          omega
        have hOPT_rem' : OPT \ insert p.1 S ⊆ ((c₀ :: cs).filter (· ≠ p.1)).toFinset :=
          fun x hx => by
            rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hx
            simpa [hx.2.1] using hOPT_rem (Finset.mem_sdiff.mpr ⟨hx.1, hx.2.2⟩)
        rw [hp_val, ← hw_ins]
        exact (densityGreedyLoop_master hf hmono hS₀_sub hOPT_feas hw_opt fuel (insert p.1 S) _
          hlen' (hnodup.filter _) (hS₀S.trans (Finset.subset_insert p.1 S))
          (disj_filter_ne_insert hdisj) (fun x hx => hw_rem x (List.mem_filter.mp hx).1)
          hOPT_rem' (by simpa only [hw_ins] using hexp_step)).imp_right
          fun ⟨e, he, hb⟩ => ⟨e, (List.mem_filter.mp he).1, hb⟩
      · refine Or.inr ⟨p.1, hp_mem, ?_⟩
        have hgap := hexp_step.trans (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr ((div_le_iff₀ hB').mpr (by linarith : _ ≤ -1 * B')))
          (sub_nonneg.mpr (hmono hS₀_sub)))
        have hmg : f (insert p.1 S) - f S ≤ marginalGain f S₀ p.1 :=
          hf.marginalGain_le p.1 hS₀S (hdisj p.1 hp_mem)
        linarith [hmono (densityGreedyLoop_spec f w B fuel (S := S) (valS := f S)
            (wS := modularSum w S) (rem := (c₀ :: cs).filter (· ≠ p.1))).1]

/-- **Monotone Submodular Generalization of Khuller–Moss–Naor `(1/2)(1 - 1/e)` Knapsack Guarantee**
(generalizing [KhullerMossNaor1999], §2, Algorithm 1 and Theorem 3, author manuscript pp. 3–5):
for every monotone submodular `f : Finset α → ℝ` with `0 ≤ f ∅`, strictly positive item weights `w`
on `xs` (`∀ x ∈ xs, 0 < w x`, excluding `w x = 0`), budget `B`, and feasible `OPT ⊆ xs.toFinset`
with `modularSum w OPT ≤ B`, `((1 - Real.exp (-1)) / 2) * f OPT ≤ f (knapsackGreedy f w B xs)`.
Note that [KhullerMossNaor1999] states Theorem 3 for weighted set coverage (budgeted maximum
coverage), which is recovered by specializing `f` to `weightedCoverage`. -/
theorem half_one_sub_exp_neg_one_mul_le_knapsackGreedy
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {w : α → ℝ} {xs : List α} (hw : ∀ x ∈ xs, 0 < w x) {B : ℝ}
    {OPT : Finset α} (hOPT_sub : OPT ⊆ xs.toFinset) (hOPT_feas : modularSum w OPT ≤ B) :
    ((1 - Real.exp (-1)) / 2) * f OPT ≤ f (knapsackGreedy f w B xs) := by
  have hw_opt : ∀ x ∈ OPT, 0 < w x := fun x hx => hw x (List.mem_toFinset.mp (hOPT_sub hx))
  obtain ⟨_, _, hsing, hgrd⟩ := knapsackGreedy_spec f w B xs
  set feas := xs.eraseDups.filter (fun x => w x ≤ B)
  have hOPT_feas_sub : OPT \ ∅ ⊆ feas.toFinset := fun x hx =>
    let hxO : x ∈ OPT := (Finset.mem_sdiff.mp hx).1
    List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_toFinset.mp (List.toFinset_eraseDups xs ▸ hOPT_sub hxO),
        decide_eq_true ((Finset.single_le_sum (fun y hy => (hw_opt y hy).le) hxO).trans hOPT_feas)⟩)
  by_cases hnil : feas = []
  · rw [show OPT = ∅ from Finset.sdiff_empty (s := OPT) ▸
      Finset.subset_empty.mp (by simpa [hnil] using hOPT_feas_sub)]
    linarith [hmono (Finset.empty_subset (knapsackGreedy f w B xs)),
      mul_nonneg (Real.exp_pos (-1)).le hf0]
  · have hmaster := densityGreedyLoop_master hf hmono (S₀ := ∅) (Finset.empty_subset OPT)
      hOPT_feas (fun x hx => hw_opt x (Finset.mem_sdiff.mp hx).1) feas.length ∅ feas rfl
      ((List.nodup_eraseDups (l := xs)).filter _) (Finset.Subset.refl ∅)
      (fun _ _ => Finset.notMem_empty _)
      (fun x hx => hw x (List.mem_toFinset.mp (List.toFinset_eraseDups xs ▸
        List.mem_toFinset.mpr (List.mem_filter.mp hx).1)))
      hOPT_feas_sub (by simp)
    simp only [modularSum_empty] at hmaster
    rcases hmaster with hbeat | ⟨e, he_feas, hbound⟩
    · have hopt_nn := nonneg_of_empty_nonneg_of_monotone hf0 hmono OPT
      linarith [hgrd hnil, mul_nonneg (Real.exp_pos (-1)).le hopt_nn]
    · have : marginalGain f ∅ e = f {e} - f ∅ := by simp [marginalGain]
      linarith [hgrd hnil, hsing e he_feas, mul_nonneg (Real.exp_pos (-1)).le hf0]

/-- Greedy `k`-element seed lemma: if `k ≤ OPT.card`, then `OPT` contains a `k`-element subset `S₀`
such that every remaining element `e ∈ OPT \ S₀` satisfies
`k * marginalGain f S₀ e ≤ f S₀ - f ∅`. -/
private theorem exists_seed_card {f : Finset α → ℝ} (hf : IsSubmodular f) {OPT : Finset α} :
    ∀ k ≤ OPT.card,
      ∃ S₀ ⊆ OPT, S₀.card = k ∧ ∀ e ∈ OPT \ S₀, (k : ℝ) * marginalGain f S₀ e ≤ f S₀ - f ∅
  | 0, _ => ⟨∅, Finset.empty_subset _, Finset.card_empty, fun _ _ => by simp⟩
  | k + 1, hk => by
    obtain ⟨S₀, hS₀_sub, hS₀_card, hS₀_mg⟩ := exists_seed_card hf k (Nat.le_of_succ_le hk)
    obtain ⟨y, hy_mem, hy_max⟩ := Finset.exists_max_image (OPT \ S₀) (marginalGain f S₀) <|
      Finset.card_pos.mp
        ((Finset.card_sdiff_of_subset hS₀_sub).symm ▸ Nat.sub_pos_of_lt (hS₀_card ▸ hk))
    obtain ⟨hyO, hy_not⟩ := Finset.mem_sdiff.mp hy_mem
    refine ⟨insert y S₀, Finset.insert_subset hyO hS₀_sub,
      by rw [Finset.card_insert_of_notMem hy_not, hS₀_card], fun e he => ?_⟩
    obtain ⟨heO, he_not⟩ := Finset.mem_sdiff.mp he
    have he_sdiff : e ∈ OPT \ S₀ :=
      Finset.mem_sdiff.mpr ⟨heO, fun h => he_not (Finset.mem_insert_of_mem h)⟩
    have hmg := hf.marginalGain_le e (Finset.subset_insert y S₀) he_not
    have hmax : marginalGain f S₀ e ≤ f (insert y S₀) - f S₀ := hy_max e he_sdiff
    push_cast
    linarith [mul_le_mul_of_nonneg_left hmg (Nat.cast_nonneg k), hS₀_mg e he_sdiff]

/-- **Sviridenko `(1 - 1/e)` Knapsack Submodular Maximization Theorem** ([Sviridenko2004], §2,
Theorem 1, pp. 42–43): for every monotone submodular `f : Finset α → ℝ` with `0 ≤ f ∅`, strictly
positive item weights `w` on `xs` (`∀ x ∈ xs, 0 < w x`, excluding `w x = 0`), budget `B`, and
feasible `OPT ⊆ xs.toFinset` with `modularSum w OPT ≤ B`,
`(1 - Real.exp (-1)) * f OPT ≤ f (sviridenkoGreedy f w B xs)`. Unlike [Sviridenko2004]'s unfiltered
greedy extension over `I \ S₀` (whose proof on p. 43 reduces WLOG to the first rejected element
lying in `OPT`), `sviridenkoGreedy` explicitly filters remaining candidates for each size-`3` seed
`S₀` by `modularSum w S₀ + w e ≤ B` and `3 * marginalGain f S₀ e ≤ f S₀`. The separated `O(n⁵)`
value-oracle query bound is proved in `Cslib.Query.countInl_sviridenkoGreedyQuery_le`. -/
theorem one_sub_exp_neg_one_mul_le_sviridenkoGreedy
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {w : α → ℝ} {xs : List α} (hw : ∀ x ∈ xs, 0 < w x) {B : ℝ}
    {OPT : Finset α} (hOPT_sub : OPT ⊆ xs.toFinset) (hOPT_feas : modularSum w OPT ≤ B) :
    (1 - Real.exp (-1)) * f OPT ≤ f (sviridenkoGreedy f w B xs) := by
  have hw_opt : ∀ x ∈ OPT, 0 < w x := fun x hx => hw x (List.mem_toFinset.mp (hOPT_sub hx))
  obtain ⟨_, _, hsmall, htriples⟩ := sviridenkoGreedy_spec f w B xs
  by_cases hcard : OPT.card ≤ 2
  · linarith [hsmall OPT hOPT_sub hcard hOPT_feas,
      mul_nonneg (Real.exp_pos (-1)).le (nonneg_of_empty_nonneg_of_monotone hf0 hmono OPT)]
  · obtain ⟨S₀, hS₀_sub, hS₀_card, hS₀_mg⟩ := exists_seed_card hf (OPT := OPT) 3 (by omega)
    have hS₀_feas : modularSum w S₀ ≤ B :=
      (Finset.sum_le_sum_of_subset_of_nonneg hS₀_sub fun x hx _ => (hw_opt x hx).le).trans hOPT_feas
    have hseed_le := htriples S₀ (hS₀_sub.trans hOPT_sub) hS₀_card hS₀_feas
    set filt := seedFilt f w B xs.eraseDups S₀
    have hOPT_filt : OPT \ S₀ ⊆ filt.toFinset := fun x hx => by
      obtain ⟨hxO, hx_notS₀⟩ := Finset.mem_sdiff.mp hx
      simp only [filt, seedFilt, seedCand, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      refine ⟨⟨⟨List.mem_toFinset.mp (List.toFinset_eraseDups xs ▸ hOPT_sub hxO), hx_notS₀⟩,
        ?_⟩, ?_⟩
      · rw [← modularSum_insert_of_notMem w hx_notS₀]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset hxO hS₀_sub)
          fun y hy _ => (hw_opt y hy).le).trans hOPT_feas
      · have := hS₀_mg x hx
        simp only [Nat.cast_ofNat, marginalGain] at this
        linarith
    have hmaster := densityGreedyLoop_master hf hmono hS₀_sub hOPT_feas
      (fun x hx => hw_opt x (Finset.mem_sdiff.mp hx).1) filt.length S₀ filt rfl
      ((((List.nodup_eraseDups (l := xs)).filter _).filter _).filter _) (Finset.Subset.refl S₀)
      (fun _ hx => (mem_seedFilt hx).2.1)
      (fun x hx => hw x (List.mem_toFinset.mp
        (List.toFinset_eraseDups xs ▸ List.mem_toFinset.mpr (mem_seedFilt hx).1)))
      hOPT_filt (by simp)
    rcases hmaster with hbeat | ⟨e, he_filt, hbound⟩
    · linarith [mul_nonneg (Real.exp_pos (-1)).le
        (nonneg_of_empty_nonneg_of_monotone hf0 hmono OPT)]
    · have hexp_gt : (1 / 3 : ℝ) < Real.exp (-1) := by
        rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)]
        exact Real.exp_one_lt_d9.trans (by norm_num)
      have hmg : 3 * marginalGain f S₀ e ≤ f S₀ := (mem_seedFilt he_filt).2.2.2
      linarith [mul_le_mul_of_nonneg_right hexp_gt.le
        (nonneg_of_empty_nonneg_of_monotone hf0 hmono S₀)]

/-- **Concrete separation (`sviridenkoGreedy` beats `knapsackGreedy` and `1 - 1/e`)**:
on 3 items with weights `(1, 10, 10)`, modular objective `(2, 10, 10)`, and budget `20`,
`OPT = {1, 2}` has value `20`, `knapsackGreedy` achieves only `12 < (1 - 1/e) * 20`, while
`sviridenkoGreedy` achieves the optimum `20`. -/
theorem exists_sviridenkoGreedy_beats_knapsackGreedy :
    ∃ (f : Finset (Fin 3) → ℝ) (w : Fin 3 → ℝ) (OPT : Finset (Fin 3)),
      IsSubmodular f ∧ Monotone f ∧ f ∅ = 0 ∧
      (∀ x ∈ ([0, 1, 2] : List (Fin 3)), 0 < w x) ∧
      OPT ⊆ ([0, 1, 2] : List (Fin 3)).toFinset ∧ modularSum w OPT ≤ 20 ∧
      f OPT = 20 ∧
      f (knapsackGreedy f w 20 [0, 1, 2]) = 12 ∧
      f (knapsackGreedy f w 20 [0, 1, 2]) < (1 - Real.exp (-1)) * f OPT ∧
      f (sviridenkoGreedy f w 20 [0, 1, 2]) = 20 := by
  let v : Fin 3 → ℝ := fun i => if i = 0 then 2 else 10
  let w : Fin 3 → ℝ := fun i => if i = 0 then 1 else 10
  let f : Finset (Fin 3) → ℝ := modularSum v
  have hmod : ∀ (g : Fin 3 → ℝ) (S : Finset (Fin 3)), modularSum g S =
      (if (0 : Fin 3) ∈ S then g 0 else 0) + (if (1 : Fin 3) ∈ S then g 1 else 0) +
      (if (2 : Fin 3) ∈ S then g 2 else 0) := fun g S => by
    rw [show modularSum g S = ∑ i ∈ Finset.univ ∩ S, g i by simp [modularSum],
      ← Finset.sum_ite_mem, Fin.sum_univ_three]
  have hf_eq : ∀ S, f S = (if (0 : Fin 3) ∈ S then 2 else 0) +
      (if (1 : Fin 3) ∈ S then 10 else 0) + (if (2 : Fin 3) ∈ S then 10 else 0) :=
    fun S => by simpa [v] using hmod v S
  have hw_eq : ∀ S, modularSum w S = (if (0 : Fin 3) ∈ S then 1 else 0) +
      (if (1 : Fin 3) ∈ S then 10 else 0) + (if (2 : Fin 3) ∈ S then 10 else 0) :=
    fun S => by simpa [w] using hmod w S
  have hw_opt : modularSum w {1, 2} ≤ 20 := by norm_num [hw_eq]
  have hf_opt : f {1, 2} = 20 := by norm_num [hf_eq]
  have hkmn : f (knapsackGreedy f w 20 [0, 1, 2]) = 12 := by
    have hfilt : ([0, 1, 2] : List (Fin 3)).eraseDups.filter (fun x => w x ≤ 20) = [0, 1, 2] := by
      rw [show ([0, 1, 2] : List (Fin 3)).eraseDups = [0, 1, 2] by decide]
      norm_num [w]
    have hgrd : densityGreedyLoop f w 20 3 ∅ (f ∅) 0 [0, 1, 2] = ({0, 1}, 12) := by
      iterate 3
        rw [densityGreedyLoop]
        norm_num [bestDensity, scanMax, hf_eq, w]
      rw [densityGreedyLoop]
      exact Prod.ext (by decide) rfl
    unfold knapsackGreedy
    rw [hfilt]
    simp only [List.length_cons, List.length_nil, hgrd]
    norm_num [scanMax, hf_eq]
  have hlt_e : (12 : ℝ) < (1 - Real.exp (-1)) * 20 := by
    rw [Real.exp_neg]
    linarith [inv_strictAnti₀ (by norm_num : (0 : ℝ) < 5 / 2)
      (lt_trans (by norm_num) Real.exp_one_gt_d9)]
  have hsvir : f (sviridenkoGreedy f w 20 [0, 1, 2]) = 20 := le_antisymm
    (by
      have hfeas := modularSum_sviridenkoGreedy_le f w (B := 20) (by norm_num) [0, 1, 2]
      rw [hw_eq] at hfeas
      rw [hf_eq]
      split_ifs at hfeas ⊢ <;> linarith)
    (hf_opt ▸ (sviridenkoGreedy_spec f w 20 [0, 1, 2]).2.2.1 {1, 2} (by decide) (by decide) hw_opt)
  exact ⟨f, w, {1, 2}, isSubmodular_modularSum v,
    monotone_modularSum fun i => by fin_cases i <;> norm_num [v], modularSum_empty v,
    fun x _ => by fin_cases x <;> norm_num [w], by decide, hw_opt, hf_opt, hkmn,
    hkmn ▸ hf_opt ▸ hlt_e, hsvir⟩

end Approximation

end Cslib.Algorithms.Lean.Submodular

/-! ## Separate value-oracle and item-weight query complexity -/

namespace Cslib.Query

open Cslib.Algorithms.Lean.Submodular

/-- Query signature requesting the knapsack weight `w x : β` of a ground element `x : α`. -/
inductive WeightQuery (α β : Type) : Type → Type where
  | weight (x : α) : WeightQuery α β β

/-- Turn a weight function `w : α → β` into a `WeightQuery α β` oracle. -/
@[expose] def WeightQuery.oracleOf {α β : Type} (w : α → β) :
    {ι : Type} → WeightQuery α β ι → ι
  | _, .weight x => w x

@[simp] theorem WeightQuery.oracleOf_weight {α β : Type} (w : α → β) (x : α) :
    WeightQuery.oracleOf w (.weight x) = w x := rfl

/-- Disjoint sum of value-oracle queries (`.inl`) and item-weight queries (`.inr`). -/
abbrev ValueWeightQuery (α β : Type) : Type → Type := SumQuery (ValueQuery α β) (WeightQuery α β)

/-- Khuller–Moss–Naor knapsack greedy algorithm as a `FreeM (ValueWeightQuery α β)` query program
charging value-oracle evaluations (`.inl`) and item-weight reads (`.inr`) separately. -/
@[expose] def knapsackGreedyQuery {α β : Type} [DecidableEq α] [Field β] [LinearOrder β]
    (xs : List α) (B : β) : FreeM (ValueWeightQuery α β) (Finset α) :=
  knapsackGreedyM (fun S => SumQuery.liftInl (.value S)) (fun x => SumQuery.liftInr (.weight x))
    B xs

/-- Sviridenko partial-enumeration knapsack greedy algorithm as a `FreeM (ValueWeightQuery α β)`
query program charging value-oracle evaluations (`.inl`) and item-weight reads (`.inr`) separately.
-/
@[expose] def sviridenkoGreedyQuery {α β : Type} [DecidableEq α] [Field β] [LinearOrder β]
    (xs : List α) (B : β) : FreeM (ValueWeightQuery α β) (Finset α) :=
  sviridenkoGreedyM (fun S => SumQuery.liftInl (.value S)) (fun x => SumQuery.liftInr (.weight x))
    B xs

section QueryAnalysis

private abbrev askVal {α β : Type} (S : Finset α) : FreeM (ValueWeightQuery α β) β :=
  SumQuery.liftInl (.value S)

private abbrev askWt {α β : Type} (x : α) : FreeM (ValueWeightQuery α β) β :=
  SumQuery.liftInr (.weight x)

/-- Lifting a program through zero-cost operations incurs zero cost. -/
private theorem cost_liftM_zero {F G : Type → Type} {γ : Type}
    (oracle : {ι : Type} → G ι → ι) (wt : {ι : Type} → G ι → ℕ)
    (h : {ι : Type} → F ι → FreeM G ι) (hz : ∀ {ι} (q : F ι), (h q).cost oracle wt = 0)
    (p : FreeM F γ) : (p.liftM h).cost oracle wt = 0 := by
  induction p with
  | pure _ => rfl
  | lift_bind _ _ ih =>
    simp only [FreeM.bind_eq_bind, FreeM.liftM_lift_bind, FreeM.cost_bind, hz, zero_add]
    exact ih _

private theorem cost_scanMaxM_le {ι γ β : Type} {F : Type → Type} [LT β] [DecidableLT β]
    (oracle : {δ : Type} → F δ → δ) (wt : {δ : Type} → F δ → ℕ)
    (step : ι → FreeM F (γ × β)) (score : γ → β → β) {bound : ℕ} :
    ∀ (best : γ) (bestVal : β) (xs : List ι),
      (∀ x ∈ xs, (step x).cost oracle wt ≤ bound) →
      (scanMaxM step score best bestVal xs).cost oracle wt ≤ xs.length * bound
  | _, _, [], _ => by simp [scanMaxM]
  | _, _, x :: xs, hstep => by
    simp only [scanMaxM, FreeM.cost_bind, List.length_cons, Nat.succ_mul, Nat.add_comm]
    split_ifs <;> exact Nat.add_le_add (hstep x List.mem_cons_self)
      (cost_scanMaxM_le oracle wt step score _ _ xs fun y hy => hstep y (List.mem_cons_of_mem x hy))

private theorem sviridenko_poly_bound {n s t : ℕ} (hn : 1 ≤ n)
    (hs : s ≤ n.choose 1 + n.choose 2) (ht : t ≤ n.choose 3) :
    1 + s + t * (1 + (n - 3) + (n - 3) * (n - 2) / 2) ≤ n ^ 5 + n := by
  rcases lt_or_ge n 3 with hn3 | hn3
  · have : t = 0 := Nat.le_zero.mp (ht.trans (Nat.choose_eq_zero_of_lt hn3).le)
    rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl <;> norm_num at hs ⊢ <;> omega
  · have hch (k : ℕ) : k.factorial * n.choose k ≤ n ^ k :=
      Nat.descFactorial_eq_factorial_mul_choose n k ▸ Nat.descFactorial_le_pow n k
    have hper : 2 * (1 + (n - 3) + (n - 3) * (n - 2) / 2) ≤ n ^ 2 := by
      have := Nat.mul_div_le ((n - 3) * (n - 2)) 2
      nlinarith [show n - 3 + 3 = n by omega, show n - 2 + 2 = n by omega]
    have hprod := Nat.mul_le_mul
      ((Nat.mul_le_mul_left 6 ht).trans (by simpa [Nat.factorial] using hch 3)) hper
    rw [Nat.choose_one_right] at hs
    nlinarith [show 2 * n.choose 2 ≤ n ^ 2 by simpa [Nat.factorial] using hch 2,
      show 27 ≤ n ^ 3 from (by decide : 27 ≤ 3 ^ 3).trans (Nat.pow_le_pow_left hn3 3),
      show n ^ 5 = n ^ 3 * n ^ 2 by ring]

variable {α β : Type} [DecidableEq α] [Field β] [LinearOrder β]
variable (oracle : {ι : Type} → ValueWeightQuery α β ι → ι)

/-- Evaluating `knapsackGreedyQuery` against any oracle agrees with `knapsackGreedy`. -/
@[simp] theorem eval_knapsackGreedyQuery (xs : List α) (B : β) :
    (knapsackGreedyQuery xs B).eval oracle =
      knapsackGreedy (fun S => oracle (.inl (.value S)))
        (fun x => oracle (.inr (.weight x))) B xs :=
  Id.pure_injective <| by
    simp [knapsackGreedyQuery,
      FreeM.isMonadHom_pure_eval oracle |>.map_knapsackGreedyM _ _ B xs]

/-- Evaluating `sviridenkoGreedyQuery` against any oracle agrees with `sviridenkoGreedy`. -/
@[simp] theorem eval_sviridenkoGreedyQuery (xs : List α) (B : β) :
    (sviridenkoGreedyQuery xs B).eval oracle =
      sviridenkoGreedy (fun S => oracle (.inl (.value S)))
        (fun x => oracle (.inr (.weight x))) B xs :=
  Id.pure_injective <| by
    simp [sviridenkoGreedyQuery,
      FreeM.isMonadHom_pure_eval oracle |>.map_sviridenkoGreedyM _ _ B xs]

omit [LinearOrder β] in
private theorem eval_readWeightsM (u : List α) :
    (readWeightsM (askWt (α := α) (β := β)) u).eval oracle =
      readWeights (fun x => oracle (.inr (.weight x))) u :=
  Id.pure_injective <| by
    simpa [readWeightsM_pure] using
      map_readWeightsM (FreeM.isMonadHom_pure_eval oracle) (askWt (α := α) (β := β)) u

omit [LinearOrder β] in
private theorem countInl_readWeightsM : ∀ (u : List α),
    SumQuery.countInl oracle (readWeightsM (askWt (α := α) (β := β)) u) = 0
  | [] => rfl
  | _ :: xs => by simp [readWeightsM, askWt, countInl_readWeightsM xs]

omit [LinearOrder β] in
private theorem countInr_readWeightsM : ∀ (u : List α),
    SumQuery.countInr oracle (readWeightsM (askWt (α := α) (β := β)) u) = u.length
  | [] => rfl
  | _ :: xs => by simp [readWeightsM, askWt, countInr_readWeightsM xs, Nat.add_comm]

omit [DecidableEq α] [Field β] in
private theorem countInl_scanMaxM_evalPairM {ι : Type} (toSet : ι → Finset α)
    (score : ι → β → β) : ∀ (best : ι) (bestVal : β) (xs : List ι),
      SumQuery.countInl oracle
        (scanMaxM (evalPairM (askVal (α := α) (β := β)) toSet) score best bestVal xs) = xs.length
  | _, _, [] => rfl
  | _, _, _ :: xs => by
    simp only [scanMaxM, evalPairM, askVal, SumQuery.countInl_bind, SumQuery.countInl_liftInl,
      SumQuery.countInl_pure, add_zero, List.length_cons]
    split_ifs <;> rw [countInl_scanMaxM_evalPairM toSet score _ _ xs] <;> omega

private theorem countInl_filterByGainM (S₀ : Finset α) (v₀ : β) : ∀ (cs : List α),
    SumQuery.countInl oracle (filterByGainM (askVal (α := α) (β := β)) S₀ v₀ cs) = cs.length
  | [] => rfl
  | _ :: xs => by
    simp only [filterByGainM, askVal, SumQuery.countInl_bind, SumQuery.countInl_liftInl,
      countInl_filterByGainM S₀ v₀ xs]
    split_ifs <;> simp [Nat.add_comm]

private theorem two_mul_countInl_densityGreedyLoopM (w : α → β) (B : β) :
    ∀ (fuel : ℕ) (S : Finset α) (valS wS : β) (rem : List α),
      fuel = rem.length → rem.Nodup →
      2 * SumQuery.countInl oracle
        (densityGreedyLoopM (askVal (α := α) (β := β)) w B fuel S valS wS rem) =
        rem.length * (rem.length + 1)
  | 0, _, _, _, [], _, _ => rfl
  | 0, _, _, _, _ :: _, hfuel, _ => nomatch hfuel
  | _ + 1, _, _, _, [], hfuel, _ => nomatch hfuel
  | fuel + 1, S, valS, wS, c₀ :: cs, hfuel, hnodup => by
    simp only [densityGreedyLoopM, askVal, SumQuery.countInl_bind, SumQuery.countInl_liftInl,
      countInl_scanMaxM_evalPairM]
    set v₀ := FreeM.eval oracle (askVal (α := α) (β := β) (insert c₀ S))
    set p := (scanMaxM (evalPairM (askVal (α := α) (β := β)) (insert · S))
      (fun x v => (v - valS) / w x) c₀ v₀ cs).eval oracle
    have hp_eval : p = bestDensity (fun T => oracle (.inl (.value T))) w S valS c₀ cs :=
      Id.pure_injective <| by
        simpa [p, v₀, askVal, bestDensity, evalPairM,
          scanMaxM_pure (m := Id) (step := fun c => (c, oracle (.inl (.value (insert c S)))))
            (fun _ => rfl)] using
          map_scanMaxM (FreeM.isMonadHom_pure_eval oracle)
            (evalPairM (askVal (α := α) (β := β)) (insert · S)) (fun x v => (v - valS) / w x)
            c₀ v₀ cs
    have hp_mem : p.1 ∈ c₀ :: cs := hp_eval ▸ (bestDensity_spec _ w S valS c₀ cs).1
    have hlen' : fuel = ((c₀ :: cs).filter (· ≠ p.1)).length := by
      rw [length_filter_ne_of_nodup hnodup hp_mem, List.length_cons] at *
      omega
    have hrec : ∀ S' v' w', 2 * SumQuery.countInl oracle
        (densityGreedyLoopM (askVal (α := α) (β := β)) w B fuel S' v' w'
          ((c₀ :: cs).filter (· ≠ p.1))) = fuel * (fuel + 1) := fun S' v' w' =>
      hlen' ▸ two_mul_countInl_densityGreedyLoopM w B fuel S' v' w' _ hlen' (hnodup.filter _)
    simp only [List.length_cons] at hfuel ⊢
    split_ifs
    · nlinarith [hrec (insert p.1 S) p.2 (wS + w p.1)]
    · nlinarith [hrec S valS wS]

private theorem countInl_tripleSeedStepM_le (w : α → β) (B : β) {u : List α} (hu : u.Nodup)
    {S₀ : Finset α} (hS₀_sub : S₀ ⊆ u.toFinset) (hS₀_card : S₀.card = 3) :
    SumQuery.countInl oracle (tripleSeedStepM (askVal (α := α) (β := β)) w B u S₀) ≤
      1 + (u.length - 3) + (u.length - 3) * (u.length - 2) / 2 := by
  simp only [tripleSeedStepM, askVal, SumQuery.countInl_bind, SumQuery.countInl_liftInl,
    countInl_filterByGainM]
  set cand := seedCand w B u S₀
  set v₀ := FreeM.eval oracle (askVal (α := α) (β := β) S₀)
  have hcand_le : cand.length ≤ u.length - 3 := (List.length_filter_le _ _).trans <| by
    have hfin : (u.filter (· ∉ S₀)).toFinset = u.toFinset \ S₀ := Finset.ext fun _ => by simp
    rw [← List.toFinset_card_of_nodup (hu.filter _), hfin,
      Finset.card_sdiff_of_subset hS₀_sub, List.toFinset_card_of_nodup hu, hS₀_card]
  set filt := (filterByGainM (askVal (α := α) (β := β)) S₀ v₀ cand).eval oracle
  have hfilt_eq : filt = cand.filter (fun x =>
      3 * (oracle (.inl (.value (insert x S₀))) - v₀) ≤ v₀) := Id.pure_injective <| by
    simpa [filt, askVal, filterByGainM_pure] using
      map_filterByGainM (FreeM.isMonadHom_pure_eval oracle) (askVal (α := α) (β := β)) S₀ v₀ cand
  have hfilt_le : filt.length ≤ u.length - 3 :=
    (hfilt_eq ▸ List.length_filter_le _ _).trans hcand_le
  have hloop_eq := two_mul_countInl_densityGreedyLoopM oracle w B filt.length S₀ v₀
    (modularSum w S₀) filt rfl (hfilt_eq ▸ ((hu.filter _).filter _).filter _)
  have hprod : filt.length * (filt.length + 1) ≤ (u.length - 3) * (u.length - 2) :=
    if hlt : u.length < 3 then by simp [show filt.length = 0 by omega]
    else Nat.mul_le_mul hfilt_le (by omega)
  omega

omit [LinearOrder β] in
private theorem countInr_readWeights_bind_liftInl {γ : Type} (xs : List α)
    (body : ∀ {m : Type → Type 1} [Monad m], (Finset α → m β) → (α → β) → m γ)
    (hmap : ∀ {m n : Type → Type 1} [Monad m] [Monad n] {φ : {δ : Type} → m δ → n δ},
      IsMonadHom m n φ → ∀ evalSet w, φ (body evalSet w) = body (fun T => φ (evalSet T)) w) :
    SumQuery.countInr oracle
        (readWeightsM (askWt (α := α) (β := β)) xs.eraseDups >>=
          fun w => body (askVal (α := α) (β := β)) w) =
      xs.toFinset.card := by
  rw [SumQuery.countInr_bind, countInr_readWeightsM, List.length_eraseDups]
  have h := hmap
    (FreeM.isMonadHom_liftM (m := FreeM (ValueWeightQuery α β)) (fun {_} => SumQuery.liftInl))
    ValueQuery.ask (FreeM.eval oracle (readWeightsM (askWt (α := α) (β := β)) xs.eraseDups))
  simp only [ValueQuery.ask, FreeM.liftM_lift] at h
  rw [← h, SumQuery.countInr, cost_liftM_zero oracle SumQuery.weightInr _
    (SumQuery.countInr_liftInl oracle), add_zero]

/-- **Exact item-weight query count for `knapsackGreedyQuery`**: every distinct ground element's
weight is read once (`xs.toFinset.card`). -/
theorem countInr_knapsackGreedyQuery_eq (xs : List α) (B : β) :
    SumQuery.countInr oracle (knapsackGreedyQuery xs B) = xs.toFinset.card :=
  countInr_readWeights_bind_liftInl oracle xs
    (fun evalSet w => knapsackGreedyBodyM evalSet w B xs.eraseDups)
    (fun hφ evalSet w => map_knapsackGreedyBodyM hφ evalSet w B xs.eraseDups)

/-- **Exact value-oracle query count for `knapsackGreedyQuery`** (original bound in the `FreeM`
query model for the oracle transcription of [KhullerMossNaor1999] Algorithm 1, which the paper
states in the explicit set-coverage model): with `m` distinct feasible candidates (`w x ≤ B`),
`knapsackGreedyQuery xs B` makes `0` value queries when `m = 0` and `(m + 1) * (m + 2) / 2` value
queries when `m ≥ 1`. -/
theorem two_mul_countInl_knapsackGreedyQuery_eq (xs : List α) (B : β) :
    let m := (xs.eraseDups.filter (fun x => oracle (.inr (.weight x)) ≤ B)).length
    2 * SumQuery.countInl oracle (knapsackGreedyQuery xs B) =
      if m = 0 then 0 else (m + 1) * (m + 2) := by
  simp only [knapsackGreedyQuery, knapsackGreedyM, knapsackGreedyBodyM,
    SumQuery.countInl_bind, countInl_readWeightsM, zero_add, eval_readWeightsM]
  rw [List.filter_congr fun x hx => by rw [readWeights_eq_of_mem _ hx]]
  cases h : xs.eraseDups.filter (fun x => oracle (.inr (.weight x)) ≤ B) with
  | nil => simp
  | cons c₀ cs =>
    simp only [SumQuery.countInl_bind, SumQuery.countInl_liftInl, countInl_scanMaxM_evalPairM,
      List.length_map, List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      SumQuery.countInl_pure, add_zero]
    have hloop := two_mul_countInl_densityGreedyLoopM oracle
      (readWeights (fun y => oracle (.inr (.weight y))) xs.eraseDups) B (c₀ :: cs).length ∅
      (FreeM.eval oracle (askVal (α := α) (β := β) ∅)) 0 (c₀ :: cs) rfl
      (h ▸ (List.nodup_eraseDups (l := xs)).filter _)
    simp only [List.length_cons] at hloop
    nlinarith

/-- Quadratic value-oracle query bound for `knapsackGreedyQuery`: at most `n * (n + 2)` value
queries where `n = xs.toFinset.card`. -/
theorem countInl_knapsackGreedyQuery_le (xs : List α) (B : β) :
    SumQuery.countInl oracle (knapsackGreedyQuery xs B) ≤
      xs.toFinset.card * (xs.toFinset.card + 2) := by
  have heq := two_mul_countInl_knapsackGreedyQuery_eq oracle xs B
  dsimp only at heq
  set m := (xs.eraseDups.filter (fun x => oracle (.inr (.weight x)) ≤ B)).length
  have hm_le : m ≤ xs.toFinset.card :=
    (List.length_filter_le _ _).trans (List.length_eraseDups xs).le
  split_ifs at heq with hm0
  · omega
  · have := Nat.mul_le_mul hm_le (Nat.add_le_add_right hm_le 2)
    nlinarith [Nat.pos_of_ne_zero hm0]

/-- Uniform `Cslib.Query.UpperBound`: `knapsackGreedyQuery · B` makes at most `n * (n + 3)` total
value and weight queries on ground lists of length at most `n`. -/
theorem knapsackGreedyQuery_upperBound (B : β) :
    UpperBound (fun xs : List α => knapsackGreedyQuery (β := β) xs B) List.length
      (fun n => n * (n + 3)) :=
  UpperBound.of_pointwise (fun _ _ h => Nat.mul_le_mul h (Nat.add_le_add_right h 3))
    fun oracle xs => by
      rw [← SumQuery.countInl_add_countInr]
      nlinarith [countInl_knapsackGreedyQuery_le oracle xs B,
        countInr_knapsackGreedyQuery_eq oracle xs B, List.toFinset_card_le xs]

/-- **Exact item-weight query count for `sviridenkoGreedyQuery`**: every distinct ground element's
weight is read once (`xs.toFinset.card`). -/
theorem countInr_sviridenkoGreedyQuery_eq (xs : List α) (B : β) :
    SumQuery.countInr oracle (sviridenkoGreedyQuery xs B) = xs.toFinset.card :=
  countInr_readWeights_bind_liftInl oracle xs
    (fun evalSet w => sviridenkoGreedyBodyM evalSet w B xs.eraseDups)
    (fun hφ evalSet w => map_sviridenkoGreedyBodyM hφ evalSet w B xs.eraseDups)

/-- **Polynomial `O(n⁵)` value-oracle query bound for `sviridenkoGreedyQuery`** ([Sviridenko2004],
Abstract p. 41, §1 p. 42, "O(n⁵) function value computations"): against every value and weight
oracle, `sviridenkoGreedyQuery xs B` makes at most `n ^ 5 + n` value queries
(`n = xs.toFinset.card`), separated from the exact `n` weight queries (no Word-RAM/TM bound is
claimed). -/
theorem countInl_sviridenkoGreedyQuery_le (xs : List α) (B : β) :
    SumQuery.countInl oracle (sviridenkoGreedyQuery xs B) ≤
      xs.toFinset.card ^ 5 + xs.toFinset.card := by
  simp only [sviridenkoGreedyQuery, sviridenkoGreedyM, sviridenkoGreedyBodyM,
    SumQuery.countInl_bind, countInl_readWeightsM, zero_add]
  set u := xs.eraseDups
  set n := xs.toFinset.card
  have hu_len : u.length = n := List.length_eraseDups xs
  have hu_nodup : u.Nodup := List.nodup_eraseDups (l := xs)
  split_ifs with hempty
  · simp
  · simp only [SumQuery.countInl_bind, SumQuery.countInl_liftInl, countInl_scanMaxM_evalPairM,
      SumQuery.countInl_pure, add_zero, ← Nat.add_assoc]
    set w := FreeM.eval oracle (readWeightsM (askWt (α := α) (β := β)) u)
    have hsmall_le : (smallSeeds w B u).length ≤ n.choose 1 + n.choose 2 :=
      (List.length_filter_le _ _).trans (by simp [List.length_sublistsLen, hu_len])
    have htriples_le : (tripleSeeds w B u).length ≤ n.choose 3 :=
      (List.length_filter_le _ _).trans (by simp [List.length_sublistsLen, hu_len])
    refine (Nat.add_le_add_left (cost_scanMaxM_le oracle SumQuery.weightInl _ _ _ _ _ fun S₀ hS₀ =>
      countInl_tripleSeedStepM_le oracle w B hu_nodup
        (subset_of_mem_sublistsLen_toFinset (List.mem_filter.mp hS₀).1)
        (card_of_mem_sublistsLen_toFinset hu_nodup (List.mem_filter.mp hS₀).1)) _).trans ?_
    rw [hu_len]
    by_cases hn0 : n = 0
    · exact absurd (by simp [List.eq_nil_of_length_eq_zero (hu_len.trans hn0), List.sublistsLen,
        List.sublistsLenAux]) hempty
    · exact sviridenko_poly_bound (Nat.pos_of_ne_zero hn0) hsmall_le htriples_le

/-- Uniform `Cslib.Query.UpperBound`: `sviridenkoGreedyQuery · B` makes at most `n ^ 5 + 2 * n`
total value and weight queries on ground lists of length at most `n`. -/
theorem sviridenkoGreedyQuery_upperBound (B : β) :
    UpperBound (fun xs : List α => sviridenkoGreedyQuery (β := β) xs B) List.length
      (fun n => n ^ 5 + 2 * n) :=
  UpperBound.of_pointwise
    (fun _ _ h => Nat.add_le_add (Nat.pow_le_pow_left h 5) (Nat.mul_le_mul_left 2 h))
    fun oracle xs => by
      rw [← SumQuery.countInl_add_countInr]
      linarith [Nat.pow_le_pow_left (List.toFinset_card_le xs) 5,
        countInl_sviridenkoGreedyQuery_le oracle xs B,
        countInr_sviridenkoGreedyQuery_eq oracle xs B, List.toFinset_card_le xs]

end QueryAnalysis

end Cslib.Query
