/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.Select.LowerBound.Certificate
public import CslibFrontier.Algorithms.Lean.Query.Select.Defs
public import CslibFrontier.Algorithms.Lean.Query.Select.MinMax.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Algorithms.Lean.Query.Bounds.DistinctInputs
import CslibFrontier.Algorithms.Lean.Query.Select.Correctness
import CslibFrontier.Algorithms.Lean.Query.Sort.LEQuery.Adversary
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Extension.Linear

/-!
# Comparison lower bounds for general-rank selection

Two worst-case comparison lower bounds for selecting an element of zero-based rank `k` (`0 ≤ k < n`)
from `n` distinct keys in cslib's comparison-query model `FreeM (LEQuery α)`:

* **Adversary lower bound** (`Cslib.Query.SelectsRankOn.exists_adversary_le_countQueries`,
  `Cslib.Query.IsRankSelectAlg.exists_adversary_le_countQueries`): some linear order forces at least
  `n - 1 + min k (n - 1 - k)` comparisons (following the crucial/non-crucial adversary of
  [BlumFloydPrattRivestTarjan1973] and [Knuth1998], Section 5.3.3). For median selection
  (`k = (n - 1) / 2` or `k = n / 2`), this yields `n - 1 + (n - 1) / 2 = ⌊3(n - 1)/2⌋`
  comparisons (`Cslib.Query.IsRankSelectAlg.lowerBound_median_adversary_infinite`).
* **Fussenegger–Gabow counting lower bound**
  (`Cslib.Query.SelectsRankOn.exists_fusseneggerGabow_le_countQueries`,
  `Cslib.Query.IsRankSelectAlg.exists_fusseneggerGabow_le_countQueries`): some linear order forces
  at least
  `max (k + ⌈log₂ (n.choose (k + 1))⌉) (n - 1 - k + ⌈log₂ (n.choose k)⌉)`
  comparisons ([FusseneggerGabow1979]). This unifies the `n - 1` minimum bound (`k = 0`),
  Kislitsyn's `n + ⌈log₂ n⌉ - 2` second-minimum bound (`k = 1`), and the exact 6-comparison lower
  bound for selecting the median of five distinct keys (`n = 5, k = 2`), showing that
  `Cslib.Query.medianFive` is optimal
  (`Cslib.Query.SelectsRankOn.exists_medianFive_countQueries_le`).

Both proofs allow arbitrary `LEQuery` comparisons, including self-comparisons and queries involving
keys outside the input list, by placing all keys outside the input strictly above the input keys.

Sharpening the median lower bound beyond `(3/2) n` to the `2n - o(n)` bound of [BentJohn1985]
remains open under issue #3279.

## Main results

* `Cslib.Query.select_isRankSelectAlg`, `Cslib.Query.IsMinAlg.toIsRankSelectAlg`,
  `Cslib.Query.IsSecondMinAlg.toIsRankSelectAlg`, `Cslib.Query.medianFive_selectsRankOn`: bridges
  from existing selection algorithms and specifications.
* `Cslib.Query.SelectsRankOn.exists_adversary_le_countQueries`,
  `Cslib.Query.IsRankSelectAlg.exists_adversary_le_countQueries`,
  `Cslib.Query.IsRankSelectAlg.lowerBound_adversary_infinite`,
  `Cslib.Query.IsRankSelectAlg.lowerBound_median_adversary_infinite`: the
  `n - 1 + min k (n - 1 - k)` adversary lower bound.
* `Cslib.Query.SelectsRankOn.exists_fusseneggerGabow_le_countQueries`,
  `Cslib.Query.IsRankSelectAlg.exists_fusseneggerGabow_le_countQueries`,
  `Cslib.Query.IsRankSelectAlg.lowerBound_fusseneggerGabow_infinite`: the Fussenegger–Gabow
  information-theoretic and crucial-comparison lower bound.
* `Cslib.Query.SelectsRankOn.exists_medianFive_countQueries_le`: `medianFive` attains the exact
  6-comparison lower bound on every five distinct keys.

## References

* [M. Blum, R. W. Floyd, V. Pratt, R. L. Rivest and R. E. Tarjan, *Time bounds for
  selection*][BlumFloydPrattRivestTarjan1973].
* [F. Fussenegger and H. N. Gabow, *A Counting Approach to Lower Bounds for Selection
  Problems*][FusseneggerGabow1979].
* [D. E. Knuth, *The Art of Computer Programming, Volume 3: Sorting and Searching*][Knuth1998],
  Section 5.3.3.
* [S. W. Bent and J. W. John, *Finding the median requires 2n comparisons*][BentJohn1985].
-/

public section

namespace Cslib.Query

variable {α : Type}

/-! ## Bridges to existing selection algorithms and specifications -/

/-- `Cslib.Query.select` instantiated with any rank function meets `IsRankSelectAlg`. -/
theorem select_isRankSelectAlg (rank : ℕ → ℕ) :
    IsRankSelectAlg (α := α) rank (fun xs => select (rank xs.length) xs) where
  correct _ _ hk r _ _ oracle horacle := select_isOrderStatistic r oracle horacle hk

/-- Any correct minimum algorithm is a correct rank-`0` selection algorithm. -/
theorem IsMinAlg.toIsRankSelectAlg {alg : List α → FreeM (LEQuery α) (Option α)}
    (halg : IsMinAlg alg) : IsRankSelectAlg (fun _ => 0) alg where
  correct xs _ hk r _ _ oracle horacle := by
    obtain ⟨m, hm, hmem, hmin⟩ := halg.correct r oracle horacle xs (List.ne_nil_of_length_pos hk)
    refine ⟨m, hm, hmem, ?_, ?_⟩
    · rw [List.countP_eq_zero.mpr fun x hx => by simp [hmin x hx]]
    · exact List.countP_pos_iff.mpr ⟨m, hmem, by simp [hmin m hmem]⟩

/-- Any correct second-minimum algorithm is a correct rank-`1` selection algorithm. -/
theorem IsSecondMinAlg.toIsRankSelectAlg {alg : List α → FreeM (LEQuery α) (Option α)}
    (halg : IsSecondMinAlg alg) : IsRankSelectAlg (fun _ => 1) alg where
  correct xs hxs hk r _ _ oracle horacle := halg.correct r oracle horacle xs hxs (by omega)

/-- `medianFive` selects the rank-`2` order statistic of its five inputs against every linear
order. -/
theorem medianFive_selectsRankOn (x : Fin 5 → α) :
    SelectsRankOn [x 0, x 1, x 2, x 3, x 4] 2 (some <$> medianFive x) := by
  intro r _ _ oracle horacle
  let xs : List α := [x 0, x 1, x 2, x 3, x 4]
  have hperm := mergeSort_perm oracle xs
  have hsorted := mergeSort_sorted r oracle horacle xs
  rw [eval_mergeSort] at hperm hsorted
  have hk : 2 < (xs.mergeSort fun a b => oracle (.le a b)).length := by
    rw [hperm.length_eq]
    simp [xs]
  refine ⟨_, by rw [FreeM.eval_map, eval_medianFive r oracle horacle x], ?_⟩
  simpa [List.getD_eq_getElem?_getD, hk] using
    List.isOrderStatistic_getElem_of_perm hperm hsorted hk

/-! ## Shared linear-order helpers -/

/-- Order `α` lexicographically by a `ℕ`-valued tier first and by `rel (tier a)` within each
tier. -/
private def tierOrderBy (tier : α → ℕ) (rel : ℕ → α → α → Prop) (a b : α) : Prop :=
  tier a < tier b ∨ (tier a = tier b ∧ rel (tier a) a b)

private theorem isLinearOrder_tierOrderBy (tier : α → ℕ) (rel : ℕ → α → α → Prop)
    [∀ i, IsLinearOrder α (rel i)] : IsLinearOrder α (tierOrderBy tier rel) where
  refl a := .inr ⟨rfl, refl_of (rel (tier a)) a⟩
  trans a b c
    | .inl h, .inl h' => .inl (h.trans h')
    | .inl h, .inr ⟨h', _⟩ => .inl (h' ▸ h)
    | .inr ⟨h, _⟩, .inl h' => .inl (h.symm ▸ h')
    | .inr ⟨h, hr1⟩, .inr ⟨h', hr2⟩ => .inr ⟨h.trans h', _root_.trans hr1 (h ▸ hr2)⟩
  antisymm a b
    | .inr ⟨h, hr1⟩, .inr ⟨_, hr2⟩ => antisymm hr1 (h ▸ hr2)
    | .inl _, .inl _ | .inl _, .inr _ | .inr _, .inl _ => by omega
  total a b := by
    rcases lt_trichotomy (tier a) (tier b) with h | h | h
    · exact .inl (.inl h)
    · exact (total_of (rel (tier a)) a b).imp (fun hr => .inr ⟨h, hr⟩)
        fun hr => .inr ⟨h.symm, h ▸ hr⟩
    · exact .inr (.inl h)

/-- Every type admits a linear order, returned without leaking a `LinearOrder` instance into the
caller's `DecidableEq` synthesis. -/
private theorem exists_linearOrder (α : Type) : ∃ r : α → α → Prop, IsLinearOrder α r := by
  let := (exists_wellFoundedLT α).choose
  exact ⟨(· ≤ ·), inferInstance⟩

/-- If `A` lies below `S \ A` and `|A| ≤ |{z ∈ S | P z}|` for a downward-closed predicate `P`,
then every element of `A` satisfies `P`. -/
private theorem mem_of_card_le_card_filter [DecidableEq α] {S A : Finset α} {r : α → α → Prop}
    {P : α → Prop} [DecidablePred P] (hlt : ∀ x ∈ A, ∀ y ∈ S \ A, r x y)
    (hdown : ∀ x y, r x y → P y → P x) (hcard : A.card ≤ (S.filter P).card) {x : α}
    (hx : x ∈ A) : P x := by
  by_contra hPx
  have hsub : S.filter P ⊆ A.erase x := fun z hz => by
    obtain ⟨hzS, hPz⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_erase.mpr ⟨fun h => hPx (h ▸ hPz), ?_⟩
    by_contra hzA
    exact hPx (hdown x z (hlt x hx z (Finset.mem_sdiff.mpr ⟨hzS, hzA⟩)) hPz)
  finset_card

/-- Under an order placing `S` strictly below `Sᶜ`, all keys below an element of `S` lie in `S`. -/
private theorem mem_of_rel_of_mem {S : Finset α} {r : α → α → Prop} [IsLinearOrder α r]
    (hSlt : ∀ x ∈ S, ∀ z ∉ S, r x z) {x y : α} (hy : y ∈ S) (hxy : r x y) : x ∈ S := by
  by_contra hx
  exact hx (antisymm hxy (hSlt y hy x hx) ▸ hy)

/-- Lift a per-nodup-input oracle lower bound to a `LowerBound` over an infinite type. -/
private theorem lowerBound_of_exists_oracle [Infinite α] {rank : ℕ → ℕ}
    {alg : List α → FreeM (LEQuery α) (Option α)} {f : ℕ → ℕ}
    (h : ∀ {xs : List α}, xs.Nodup → rank xs.length < xs.length →
      ∃ g : α → α → Bool, IsLinearOrder α (fun a b => g a b = true) ∧
        f xs.length ≤ (alg xs).countQueries (LEQuery.oracleOf g)) :
    LowerBound alg List.length (fun n => if rank n < n then f n else 0) := by
  refine LowerBound.of_nodup fun xs hxs => ?_
  by_cases hk : rank xs.length < xs.length
  · obtain ⟨g, -, hg⟩ := h hxs hk
    exact ⟨LEQuery.oracleOf g, by simpa [hk] using hg⟩
  · exact ⟨LEQuery.oracleOf fun _ _ => true, by simp [hk]⟩

/-! ## General-rank adversary lower bound: `n - 1 + min k (n - 1 - k)` -/

section Adversary

open Classical in
/-- Whether query `q` crosses between `L` and `H`. -/
private noncomputable def crosses (L H : Finset α) (q : α × α) : Bool :=
  decide ((q.1 ∈ L ∧ q.2 ∈ H) ∨ (q.2 ∈ L ∧ q.1 ∈ H))

open Classical in
/-- Adversary invariant for the `n - 1 + min k (n - 1 - k)` bound on input set `S` and rank `k`:
`L` (`|L| ≤ k`) and `H` (`|H| ≤ |S| - 1 - k`) are disjoint subsets of `S` ordered `L < U < H < Sᶜ`,
at least `max |L| |H|` queries in `T` cross between `L` and `H`, and until `L` or `H` reaches its
quota no comparison in `T` between two distinct elements of `S` touches `U = S \ (L ∪ H)`. -/
private def AdvInv (S : Finset α) (k : ℕ) (r : α → α → Prop) (T : List (α × α)) : Prop :=
  ∃ L H : Finset α,
    L ⊆ S ∧ H ⊆ S ∧ Disjoint L H ∧ L.card ≤ k ∧ H.card ≤ S.card - 1 - k ∧
    (∀ x ∈ L, ∀ y ∈ S \ L, r x y) ∧
    (∀ x ∈ S \ H, ∀ y ∈ H, r x y) ∧
    (∀ x ∈ S, ∀ z ∉ S, r x z) ∧
    L.card ≤ (T.filter (crosses L H)).length ∧
    H.card ≤ (T.filter (crosses L H)).length ∧
    (L.card < k → H.card < S.card - 1 - k →
      ∀ c d, (c, d) ∈ T → c ∈ S → d ∈ S → c ≠ d → c ∈ L ∪ H ∧ d ∈ L ∪ H)

open Classical in
/-- Reorder `r` into tiers `L' < U' < H' < Sᶜ`, preserving all earlier answers in `T` whenever
every strict comparison in `T` within `S` stays inside `L ∪ H ⊆ L' ∪ H'`. -/
private theorem adv_rebalance {S L H L' H' : Finset α} {r : α → α → Prop} [IsLinearOrder α r]
    {T : List (α × α)} (hL'S : L' ⊆ S) (hH'S : H' ⊆ S) (hdisj' : Disjoint L' H')
    (hLL' : L ⊆ L') (hHH' : H ⊆ H')
    (hLlt : ∀ x ∈ L, ∀ y ∈ S \ L, r x y) (hSlt : ∀ x ∈ S, ∀ z ∉ S, r x z)
    (hT : ∀ c d, (c, d) ∈ T → c ∈ S → d ∈ S → c ≠ d → c ∈ L ∪ H ∧ d ∈ L ∪ H) :
    let tier : α → ℕ := fun x =>
      if x ∈ L' then 0 else if x ∈ H' then 2 else if x ∈ S then 1 else 3
    let s := tierOrderBy tier (fun _ => r)
    IsLinearOrder α s ∧ (∀ c d, (c, d) ∈ T → (r c d ↔ s c d)) ∧
      (∀ x ∈ L', ∀ y ∈ S \ L', s x y) ∧
      (∀ x ∈ S \ H', ∀ y ∈ H', s x y) ∧
      (∀ x ∈ S, ∀ z ∉ S, s x z) := by
  intro tier s
  have hL'S' := Finset.subset_iff.mp hL'S
  have hH'S' := Finset.subset_iff.mp hH'S
  have hdisj := Finset.disjoint_left.mp hdisj'
  have hLL := Finset.subset_iff.mp hLL'
  have hHH := Finset.subset_iff.mp hHH'
  have htier_lt {u v : α} (huv : (u, v) ∈ T ∨ (v, u) ∈ T) (ht : tier u < tier v) : r u v := by
    have hne : u ≠ v := by grind
    by_cases hvS : v ∈ S
    · have huS : u ∈ S := by grind
      have hLH : u ∈ L ∪ H ∧ v ∈ L ∪ H :=
        huv.elim (fun h => hT u v h huS hvS hne) fun h => (hT v u h hvS huS hne.symm).symm
      exact hLlt u (by grind) v (by grind)
    · exact hSlt u (by grind) v hvS
  refine ⟨isLinearOrder_tierOrderBy tier (fun _ => r), fun c d hcd => ?_,
    fun x hx y hy => by grind [tierOrderBy],
    fun x hx y hy => by grind [tierOrderBy],
    fun x hx z hz => by grind [tierOrderBy]⟩
  rcases lt_trichotomy (tier c) (tier d) with h | h | h
  · exact iff_of_true (htier_lt (.inl hcd) h) (.inl h)
  · simp [s, tierOrderBy, h]
  · exact iff_of_false
      (fun h' => h.ne' (congrArg tier (antisymm h' (htier_lt (.inr hcd) h))))
      (by simp only [s, tierOrderBy]; omega)

open Classical in
private theorem adv_step (S : Finset α) (k : ℕ) (r : α → α → Prop) [IsLinearOrder α r]
    (T : List (α × α)) (hinv : AdvInv S k r T) (a b : α) :
    ∃ s, IsLinearOrder α s ∧ (∀ c d, (c, d) ∈ T → (r c d ↔ s c d)) ∧
      AdvInv S k s (T ++ [(a, b)]) := by
  obtain ⟨L, H, hLS, hHS, hdisj, hLk, hHk, hLlt, hHlt, hSlt, hLc, hHc, hU⟩ := hinv
  by_cases hact : L.card < k ∧ H.card < S.card - 1 - k ∧
      a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ ¬ (a ∈ L ∪ H ∧ b ∈ L ∪ H)
  swap
  · refine ⟨r, inferInstance, fun _ _ _ => Iff.rfl, L, H, hLS, hHS, hdisj, hLk, hHk, hLlt, hHlt,
      hSlt, by simp only [List.filter_append, List.length_append]; omega,
      by simp only [List.filter_append, List.length_append]; omega,
      fun h1 h2 c d hcd hcS hdS hne => by
        rcases List.mem_append.mp hcd with hcd | hcd
        · exact hU h1 h2 c d hcd hcS hdS hne
        · grind⟩
  obtain ⟨hLk_lt, hHk_lt, haS, hbS, hab, hnotboth⟩ := hact
  have step {u v : α} (huS : u ∈ S) (hvS : v ∈ S) (huv : u ≠ v) (huH : u ∉ H) (hvL : v ∉ L)
      (hpair : (a = u ∧ b = v) ∨ (b = u ∧ a = v)) :
      ∃ s, IsLinearOrder α s ∧ (∀ c d, (c, d) ∈ T → (r c d ↔ s c d)) ∧
        AdvInv S k s (T ++ [(a, b)]) := by
    let L' := insert u L
    let H' := insert v H
    have hL'S : L' ⊆ S := Finset.insert_subset huS hLS
    have hH'S : H' ⊆ S := Finset.insert_subset hvS hHS
    have hdisj' : Disjoint L' H' := Finset.disjoint_insert_left.mpr
      ⟨by simp [H', huv, huH], Finset.disjoint_insert_right.mpr ⟨hvL, hdisj⟩⟩
    have hLL' : L ⊆ L' := Finset.subset_insert _ _
    have hHH' : H ⊆ H' := Finset.subset_insert _ _
    obtain ⟨hs, hkeep, hL'lt, hH'lt, hS'lt⟩ :=
      adv_rebalance hL'S hH'S hdisj' hLL' hHH' hLlt hSlt (hU hLk_lt hHk_lt)
    have hmono : (T.filter (crosses L H)).length ≤ (T.filter (crosses L' H')).length := by
      simp only [← List.countP_eq_length_filter]
      exact List.countP_mono_left fun q _ hq => by grind [crosses]
    have hnew : ((T ++ [(a, b)]).filter (crosses L' H')).length =
        (T.filter (crosses L' H')).length + 1 := by
      have : crosses L' H' (a, b) = true := by grind [crosses]
      simp [List.filter_append, this]
    refine ⟨_, hs, hkeep, L', H', hL'S, hH'S, hdisj', (Finset.card_insert_le u L).trans hLk_lt,
      (Finset.card_insert_le v H).trans hHk_lt, hL'lt, hH'lt, hS'lt,
      hnew ▸ (Finset.card_insert_le u L).trans (Nat.add_le_add_right (hLc.trans hmono) 1),
      hnew ▸ (Finset.card_insert_le v H).trans (Nat.add_le_add_right (hHc.trans hmono) 1),
      fun _ _ c d hcd hcS hdS hne => ?_⟩
    rcases List.mem_append.mp hcd with hcd | hcd
    · have := hU hLk_lt hHk_lt c d hcd hcS hdS hne
      grind
    · grind
  have := Finset.disjoint_left.mp hdisj
  by_cases h : a ∈ H ∨ b ∈ L
  · exact step hbS haS hab.symm (by grind) (by grind) (.inr ⟨rfl, rfl⟩)
  · exact step haS hbS hab (by grind) (by grind) (.inl ⟨rfl, rfl⟩)

/-- **General-rank adversary lower bound, per program.** For every comparison program selecting
zero-based rank `k < n` on a list of `n` distinct keys, some linear order forces at least
`n - 1 + min k (n - 1 - k)` comparisons ([BlumFloydPrattRivestTarjan1973]; [Knuth1998],
Section 5.3.3). -/
theorem SelectsRankOn.exists_adversary_le_countQueries {xs : List α} {k : ℕ}
    {p : FreeM (LEQuery α) (Option α)} (hp : SelectsRankOn xs k p) (hxs : xs.Nodup)
    (hk : k < xs.length) :
    ∃ f : α → α → Bool, IsLinearOrder α (fun a b => f a b = true) ∧
      xs.length - 1 + min k (xs.length - 1 - k) ≤ p.countQueries (LEQuery.oracleOf f) := by
  classical
  let S := xs.toFinset
  have hScard : S.card = xs.length := List.toFinset_card_of_nodup hxs
  obtain ⟨r_base, hr_base⟩ := exists_linearOrder α
  let r₀ : α → α → Prop := tierOrderBy (fun x => if x ∈ S then 0 else 1) (fun _ => r_base)
  have hr₀ : IsLinearOrder α r₀ := isLinearOrder_tierOrderBy _ _
  have hinit : AdvInv S k r₀ [] :=
    ⟨∅, ∅, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      fun x hx z hz => .inl (by simp [hx, hz]), by simp, by simp, by simp⟩
  obtain ⟨f, hr, hinv⟩ := LEQuery.exists_adversary_run_from p (AdvInv S k) r₀ hr₀ hinit
    (fun r hr T hT a b => @adv_step α S k r hr T hT a b)
  refine ⟨f, hr, ?_⟩
  let r : α → α → Prop := fun a b => f a b = true
  have horacle : ∀ a b, LEQuery.oracleOf f (.le a b) = decide (r a b) := fun a b => by simp [r]
  obtain ⟨L, H, hLS, hHS, hdisj, hLk, hHk, hLlt, hHlt, hSlt, hLc, hHc, hU⟩ := hinv
  obtain ⟨m, hm, hstat, hlo, hhi⟩ := hp.observedPaths hxs r (LEQuery.oracleOf f) horacle
  obtain ⟨m', hm', -, hcross_bound⟩ :=
    hp.length_sub_one_add_crossing_le_countQueries hxs r (LEQuery.oracleOf f) horacle
  obtain rfl : m = m' := Option.some.inj (hm.symm.trans hm')
  have hmS : m ∈ S := List.mem_toFinset.mpr hstat.mem
  -- Step 1: At termination, either `L` or `H` reached its quota; otherwise an uncompared `u ∈ U`
  -- distinct from `m` would have no observed path to or from `m`.
  have hsat : L.card = k ∨ H.card = S.card - 1 - k := by
    by_contra hnot
    have hLlt_k : L.card < k := by omega
    have hHlt_k : H.card < S.card - 1 - k := by omega
    obtain ⟨u, hu⟩ : ((S \ (L ∪ H)).erase m).Nonempty := by finset_card
    obtain ⟨hum, huS, huLH⟩ := by simpa only [Finset.mem_erase, Finset.mem_sdiff] using hu
    have hbad {v : α} (hvS : v ∈ S) (hne : u ≠ v)
        (hT : (u, v) ∈ LEQuery.queriedPairs (LEQuery.oracleOf f) p ∨
          (v, u) ∈ LEQuery.queriedPairs (LEQuery.oracleOf f) p) :
        False :=
      hT.elim (fun h => huLH (hU hLlt_k hHlt_k u v h huS hvS hne).1)
        fun h => huLH (hU hLlt_k hHlt_k v u h hvS huS hne.symm).2
    rcases total_of r u m with hum_le | hmu_le
    · obtain rfl | ⟨v, ⟨hne, -, hT⟩, hvm⟩ :=
        Relation.ReflTransGen.cases_head (hlo u (List.mem_toFinset.mp huS) hum_le)
      · exact hum rfl
      · exact hbad (mem_of_rel_of_mem hSlt hmS (rel_of_reflTransGen_observedBefore (r := r) hvm))
          hne hT
    · rcases hhi u (List.mem_toFinset.mp huS) hmu_le with _ | ⟨-, ⟨hne, hvu, hT⟩⟩
      · exact hum rfl
      · exact hbad (mem_of_rel_of_mem hSlt huS hvu) hne.symm hT.symm
  -- Step 2: Every element of `L` lies strictly below `m`, and every element of `H` strictly above.
  obtain ⟨hcard_lo, hcard_hi⟩ := card_lt_and_gt_of_isOrderStatistic hxs hstat
  have hL_below : ∀ x ∈ L, x ≠ m ∧ r x m := fun x =>
    mem_of_card_le_card_filter (P := fun z => z ≠ m ∧ r z m) hLlt
      (fun _ _ hxy ⟨hym, hrm⟩ => ⟨fun h => hym (antisymm hrm (h ▸ hxy)), _root_.trans hxy hrm⟩)
      (by rw [hcard_lo]; exact hLk)
  have hH_above : ∀ y ∈ H, y ≠ m ∧ r m y := fun y =>
    mem_of_card_le_card_filter (r := Function.swap r) (P := fun z => z ≠ m ∧ r m z)
      (fun x hx y hy => hHlt y hy x hx)
      (fun _ _ hyx ⟨hym, hmy⟩ => ⟨fun h => hym (antisymm (h ▸ hyx) hmy), _root_.trans hmy hyx⟩)
      (by rw [hcard_hi, ← hScard]; exact hHk)
  -- Step 3: Every `L`-vs-`H` comparison strictly crosses `m`.
  have hcross_le :
      ((LEQuery.queriedPairs (LEQuery.oracleOf f) p).filter (crosses L H)).length ≤
      ((LEQuery.queriedPairs (LEQuery.oracleOf f) p).filter fun q =>
        decide ((q.1 ≠ m ∧ r q.1 m ∧ q.2 ≠ m ∧ r m q.2) ∨
          (q.2 ≠ m ∧ r q.2 m ∧ q.1 ≠ m ∧ r m q.1))).length := by
    simp only [← List.countP_eq_length_filter]
    exact List.countP_mono_left fun q _ hq => by grind [crosses]
  omega

/-- **General-rank adversary lower bound for an algorithm.** -/
theorem IsRankSelectAlg.exists_adversary_le_countQueries {rank : ℕ → ℕ}
    {alg : List α → FreeM (LEQuery α) (Option α)} (halg : IsRankSelectAlg rank alg)
    {xs : List α} (hxs : xs.Nodup) (hk : rank xs.length < xs.length) :
    ∃ f : α → α → Bool, IsLinearOrder α (fun a b => f a b = true) ∧
      xs.length - 1 + min (rank xs.length) (xs.length - 1 - rank xs.length) ≤
        (alg xs).countQueries (LEQuery.oracleOf f) :=
  (halg.correct xs hxs hk).exists_adversary_le_countQueries hxs hk

/-- **General-rank adversary lower bound**, as a `Cslib.Query.LowerBound` over an infinite type. -/
theorem IsRankSelectAlg.lowerBound_adversary_infinite [Infinite α] {rank : ℕ → ℕ}
    {alg : List α → FreeM (LEQuery α) (Option α)} (halg : IsRankSelectAlg rank alg) :
    LowerBound alg List.length
      (fun n => if rank n < n then n - 1 + min (rank n) (n - 1 - rank n) else 0) :=
  lowerBound_of_exists_oracle fun hxs hk => halg.exists_adversary_le_countQueries hxs hk

/-- **Median adversary lower bound**, as a `Cslib.Query.LowerBound` over an infinite type:
selecting the lower median of `n` elements requires at least `n - 1 + (n - 1) / 2 = ⌊3(n - 1)/2⌋`
comparisons. -/
theorem IsRankSelectAlg.lowerBound_median_adversary_infinite [Infinite α]
    {alg : List α → FreeM (LEQuery α) (Option α)}
    (halg : IsRankSelectAlg (fun n => (n - 1) / 2) alg) :
    LowerBound alg List.length (fun n => n - 1 + (n - 1) / 2) := by
  convert halg.lowerBound_adversary_infinite using 1
  ext n
  split_ifs <;> omega

end Adversary

/-! ## Fussenegger–Gabow information-theoretic and crucial-comparison lower bound -/

section FusseneggerGabow

/-- Directed reachability along the strict comparison edges `E`. -/
private def Reaches (E : List (α × α)) (u v : α) : Prop :=
  Relation.ReflTransGen (fun a b => (a, b) ∈ E) u v

/-- A directed edge list `E` is acyclic if no edge `(u, v) ∈ E` has a return path `v →* u`. -/
private def Acyclic (E : List (α × α)) : Prop :=
  ∀ u v, (u, v) ∈ E → ¬ Reaches E v u

private theorem reaches_cons {E : List (α × α)} {x y a b : α}
    (h : Reaches ((x, y) :: E) a b) : Reaches E a b ∨ (Reaches E a x ∧ Reaches E y b) := by
  induction h with
  | refl => exact .inl .refl
  | tail _ hstep ih =>
    rcases List.mem_cons.mp hstep with heq | hmem
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact .inr ⟨ih.elim id And.left, .refl⟩
    · exact ih.imp (·.tail hmem) fun ⟨h1, h2⟩ => ⟨h1, h2.tail hmem⟩

private theorem acyclic_cons_iff {E : List (α × α)} {x y : α} :
    Acyclic ((x, y) :: E) ↔ Acyclic E ∧ ¬ Reaches E y x := by
  have hmono : ∀ {a b}, Reaches E a b → Reaches ((x, y) :: E) a b :=
    fun h => Relation.ReflTransGen.mono (fun _ _ => List.mem_cons_of_mem _) _ _ h
  refine ⟨fun h => ⟨fun u v huv hvu => h u v (List.mem_cons_of_mem _ huv) (hmono hvu),
      fun hyx => h x y (List.mem_cons_self ..) (hmono hyx)⟩, ?_⟩
  rintro ⟨hE, hnyx⟩ u v huv hvu
  rcases List.mem_cons.mp huv with heq | hmem
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact hnyx (reaches_cons hvu |>.elim id And.left)
  · rcases reaches_cons hvu with h | ⟨hvx, hyu⟩
    · exact hE u v hmem h
    · exact hnyx ((hyu.tail hmem).trans hvx)

private theorem acyclic_not_antisymm {E : List (α × α)} (hE : Acyclic E) {a b : α}
    (hab : Reaches E a b) (hba : Reaches E b a) : a = b := by
  rcases Relation.ReflTransGen.cases_head hab with rfl | ⟨c, hac, hcb⟩
  · rfl
  · exact (hE a c hac (hcb.trans hba)).elim

/-- A linear order `r` extending the strict comparisons `E` on `S` and placing all of `S` strictly
below `Sᶜ` (ordered by `r₀` on `Sᶜ`). -/
private def Extends (S : Finset α) (r₀ : α → α → Prop) (E : List (α × α))
    (r : α → α → Prop) : Prop :=
  IsLinearOrder α r ∧
    (∀ u v, (u, v) ∈ E → u ≠ v ∧ r u v) ∧
    (∀ x ∈ S, ∀ z ∉ S, r x z) ∧
    (∀ z₁ ∉ S, ∀ z₂ ∉ S, r z₁ z₂ ↔ r₀ z₁ z₂)

/-- Any acyclic edge list `E` on `S` with a downward-closed subset `L ⊆ S` extends to a linear
order `r` with `L < S \ L < Sᶜ` agreeing with `r₀` on `Sᶜ`. -/
private theorem exists_extends_split [DecidableEq α] {S L : Finset α} {r₀ : α → α → Prop}
    [IsLinearOrder α r₀] {E : List (α × α)} (hE : Acyclic E)
    (hES : ∀ u v, (u, v) ∈ E → u ∈ S ∧ v ∈ S ∧ u ≠ v) (hLS : L ⊆ S)
    (hdown : ∀ u v, (u, v) ∈ E → v ∈ L → u ∈ L) :
    ∃ r : α → α → Prop, Extends S r₀ E r ∧ ∀ x ∈ L, ∀ y ∈ S \ L, r x y := by
  have : IsPartialOrder α (Reaches E) :=
    { refl := fun _ => .refl
      trans := fun _ _ _ => .trans
      antisymm := fun _ _ => acyclic_not_antisymm hE }
  obtain ⟨rE, hrE, hord⟩ := extend_partialOrder (Reaches E)
  let tier : α → ℕ := fun x => if x ∈ L then 0 else if x ∈ S then 1 else 2
  let rel : ℕ → α → α → Prop := fun i => if i = 2 then r₀ else rE
  have : ∀ i, IsLinearOrder α (rel i) := fun i => by
    dsimp only [rel]
    split_ifs <;> assumption
  have hLS' := Finset.subset_iff.mp hLS
  exact ⟨tierOrderBy tier rel, ⟨isLinearOrder_tierOrderBy tier rel,
    fun u v huv => by
      have := hES u v huv
      have := hord u v (.single huv)
      have := hdown u v huv
      grind [tierOrderBy],
    fun x hx z hz => by grind [tierOrderBy],
    fun z₁ hz₁ z₂ hz₂ => by grind [tierOrderBy]⟩,
    fun x hx y hy => by grind [tierOrderBy]⟩

/-- Undirected reachability inside `L` along edges of `E` with both endpoints in `L`. -/
private def UndirReach (E : List (α × α)) (L : Finset α) (x y : α) : Prop :=
  Relation.ReflTransGen (fun a b => a ∈ L ∧ b ∈ L ∧ ((a, b) ∈ E ∨ (b, a) ∈ E)) x y

private theorem undirReach_symm {E : List (α × α)} {L : Finset α} {x y : α}
    (h : UndirReach E L x y) : UndirReach E L y x :=
  have : Std.Symm (fun a b => a ∈ L ∧ b ∈ L ∧ ((a, b) ∈ E ∨ (b, a) ∈ E)) :=
    ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  (Relation.ReflTransGen.stdSymm
    (r := fun a b => a ∈ L ∧ b ∈ L ∧ ((a, b) ∈ E ∨ (b, a) ∈ E))).symm _ _ h

open Classical in
/-- The connected component of `x` in the undirected graph `(L, E ∩ (L × L))`. -/
private noncomputable def comp (E : List (α × α)) (L : Finset α) (x : α) : Finset α :=
  L.filter fun y => UndirReach E L x y

open Classical in
/-- The number of connected components of the undirected graph `(L, E ∩ (L × L))`. -/
private noncomputable def cc (E : List (α × α)) (L : Finset α) : ℕ :=
  (L.image (comp E L)).card

private theorem comp_eq_iff {E : List (α × α)} {L : Finset α} {x z : α} (hx : x ∈ L) :
    comp E L z = comp E L x ↔ UndirReach E L z x := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : x ∈ comp E L z := h.symm ▸ (Finset.mem_filter.mpr ⟨hx, .refl⟩ : x ∈ comp E L x)
    exact (Finset.mem_filter.mp this).2
  · ext w
    simp only [comp, Finset.mem_filter]
    exact ⟨fun ⟨hw, hzw⟩ => ⟨hw, (undirReach_symm h).trans hzw⟩,
      fun ⟨hw, hxw⟩ => ⟨hw, h.trans hxw⟩⟩

private theorem cc_nil (L : Finset α) : cc [] L = L.card := by
  classical
  have hcomp : ∀ x ∈ L, comp [] L x = {x} := fun x hx => Finset.ext fun y => by
    simp only [comp, Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨_, h⟩ => (Relation.ReflTransGen.cases_head h).elim Eq.symm
      fun ⟨_, ⟨_, _, hmem⟩, _⟩ => by simp at hmem, ?_⟩
    rintro rfl
    exact ⟨hx, .refl⟩
  rw [cc, Finset.image_congr hcomp, Finset.card_image_of_injective _ Finset.singleton_injective]

private theorem cc_eq_one {E : List (α × α)} {L : Finset α} {m : α} (hm : m ∈ L)
    (hconn : ∀ x ∈ L, UndirReach E L x m) : cc E L = 1 := by
  classical
  have hcomp : ∀ x ∈ L, comp E L x = L := fun x hx => by
    ext y
    simp only [comp, Finset.mem_filter, and_iff_left_iff_imp]
    exact fun hy => (hconn x hx).trans (undirReach_symm (hconn y hy))
  rw [cc, Finset.image_congr hcomp, Finset.image_const ⟨m, hm⟩, Finset.card_singleton]

private theorem undirReach_cons_iff {E : List (α × α)} {L : Finset α} {x y a b : α} :
    UndirReach ((x, y) :: E) L a b ↔
      UndirReach E L a b ∨
      (x ∈ L ∧ y ∈ L ∧
        ((UndirReach E L a x ∧ UndirReach E L y b) ∨
          (UndirReach E L a y ∧ UndirReach E L x b))) := by
  constructor
  · intro h
    induction h with
    | refl => exact .inl .refl
    | @tail c d _ hstep ih =>
      obtain ⟨hcL, hdL, hmem⟩ := hstep
      rcases (by simp only [List.mem_cons] at hmem; tauto :
          (c, d) = (x, y) ∨ (d, c) = (x, y) ∨ ((c, d) ∈ E ∨ (d, c) ∈ E)) with
        heq | heq | hE
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact match ih with
          | .inr ⟨_, _, .inr ⟨hay, _⟩⟩ => .inl hay
          | .inl hax | .inr ⟨_, _, .inl ⟨hax, _⟩⟩ => .inr ⟨hcL, hdL, .inl ⟨hax, .refl⟩⟩
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact match ih with
          | .inr ⟨_, _, .inl ⟨hax, _⟩⟩ => .inl hax
          | .inl hay | .inr ⟨_, _, .inr ⟨hay, _⟩⟩ => .inr ⟨hdL, hcL, .inr ⟨hay, .refl⟩⟩
      · exact ih.imp (·.tail ⟨hcL, hdL, hE⟩) fun ⟨hxL, hyL, h⟩ =>
          ⟨hxL, hyL, h.imp (fun ⟨h1, h2⟩ => ⟨h1, h2.tail ⟨hcL, hdL, hE⟩⟩)
            fun ⟨h1, h2⟩ => ⟨h1, h2.tail ⟨hcL, hdL, hE⟩⟩⟩
  · have hmono : ∀ {u v}, UndirReach E L u v → UndirReach ((x, y) :: E) L u v :=
      fun h => Relation.ReflTransGen.mono
        (fun _ _ hs => ⟨hs.1, hs.2.1, hs.2.2.imp (.tail _) (.tail _)⟩) _ _ h
    rintro (h | ⟨hxL, hyL, ⟨hax, hyb⟩ | ⟨hay, hxb⟩⟩)
    · exact hmono h
    · exact ((hmono hax).tail ⟨hxL, hyL, .inl (List.mem_cons_self ..)⟩).trans (hmono hyb)
    · exact ((hmono hay).tail ⟨hyL, hxL, .inr (List.mem_cons_self ..)⟩).trans (hmono hxb)

private theorem cc_cons_eq {E : List (α × α)} {L : Finset α} {x y : α}
    (h : x ∈ L → y ∈ L → UndirReach E L x y) : cc ((x, y) :: E) L = cc E L := by
  classical
  have hiff (a b : α) : UndirReach ((x, y) :: E) L a b ↔ UndirReach E L a b := by
    rw [undirReach_cons_iff]
    exact ⟨fun h' => h'.elim id fun ⟨hx, hy, h''⟩ => h''.elim
      (fun ⟨hax, hyb⟩ => (hax.trans (h hx hy)).trans hyb)
      fun ⟨hay, hxb⟩ => (hay.trans (undirReach_symm (h hx hy))).trans hxb, .inl⟩
  refine congrArg Finset.card (Finset.image_congr fun z _ => Finset.ext fun w => ?_)
  simp [comp, hiff]

private theorem cc_cons_of_not_reach {E : List (α × α)} {L : Finset α} {x y : α}
    (hx : x ∈ L) (hy : y ∈ L) (hnot : ¬ UndirReach E L x y) :
    2 ≤ cc E L ∧ cc ((x, y) :: E) L = cc E L - 1 := by
  classical
  set Cx := comp E L x
  set Cy := comp E L y
  set Cs := L.image (comp E L)
  have hCx_mem : Cx ∈ Cs := Finset.mem_image_of_mem _ hx
  have hCy_mem : Cy ∈ Cs := Finset.mem_image_of_mem _ hy
  have hCx_ne_Cy : Cx ≠ Cy := fun h => hnot ((comp_eq_iff hy).mp h)
  have hmerge_x : comp ((x, y) :: E) L x = Cx ∪ Cy := by
    ext w
    simp only [comp, Finset.mem_filter, Finset.mem_union, Cx, Cy, undirReach_cons_iff]
    have : UndirReach E L x x := .refl
    grind
  have hmerge {z : α} (h : UndirReach E L z x ∨ UndirReach E L z y) :
      comp ((x, y) :: E) L z = Cx ∪ Cy := by
    rw [← hmerge_x, comp_eq_iff hx, undirReach_cons_iff]
    exact h.imp id fun hzy => ⟨hx, hy, .inr ⟨hzy, .refl⟩⟩
  have hsame {z : α} (hzx : ¬ UndirReach E L z x) (hzy : ¬ UndirReach E L z y) :
      comp ((x, y) :: E) L z = comp E L z := by
    ext w
    simp only [comp, Finset.mem_filter, undirReach_cons_iff]
    grind
  have himg : L.image (comp ((x, y) :: E) L) = insert (Cx ∪ Cy) ((Cs.erase Cx).erase Cy) := by
    ext C
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase, Cs]
    constructor
    · rintro ⟨z, hz, rfl⟩
      by_cases h : UndirReach E L z x ∨ UndirReach E L z y
      · exact .inl (hmerge h)
      · push Not at h
        rw [hsame h.1 h.2]
        exact .inr ⟨mt (comp_eq_iff hy).mp h.2, mt (comp_eq_iff hx).mp h.1, z, hz, rfl⟩
    · rintro (rfl | ⟨hCneCy, hCneCx, z, hz, rfl⟩)
      · exact ⟨x, hx, hmerge_x⟩
      · exact ⟨z, hz, hsame (mt (comp_eq_iff hx).mpr hCneCx) (mt (comp_eq_iff hy).mpr hCneCy)⟩
  have hnotmem : Cx ∪ Cy ∉ (Cs.erase Cx).erase Cy := by
    simp only [Finset.mem_erase, Finset.mem_image, Cs]
    rintro ⟨_, hneCx, z, -, heq⟩
    have hxCz : x ∈ comp E L z :=
      heq ▸ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, .refl⟩)
    exact hneCx (heq.symm.trans ((comp_eq_iff hx).mpr (Finset.mem_filter.mp hxCz).2))
  have hdisj_xy : Disjoint ({Cx} : Finset (Finset α)) {Cy} :=
    Finset.disjoint_singleton.mpr hCx_ne_Cy
  change 2 ≤ Cs.card ∧ (L.image (comp ((x, y) :: E) L)).card = Cs.card - 1
  rw [himg]
  exact ⟨by finset_card, by finset_card⟩

/-- A subset `L ⊆ S` of size `k + 1` is compatible with the strict comparisons `E` if `E` is
acyclic and `L` is downward-closed under `E`. -/
private def Compat (S : Finset α) (k : ℕ) (E : List (α × α)) (L : Finset α) : Prop :=
  Acyclic E ∧ L ∈ S.powersetCard (k + 1) ∧ ∀ u v, (u, v) ∈ E → v ∈ L → u ∈ L

open Classical in
/-- The Fussenegger–Gabow potential: sum of `2 ^ (cc E L - 1)` over all subsets `L ⊆ S` of size
`k + 1` compatible with `E`. -/
private noncomputable def phi (S : Finset α) (k : ℕ) (E : List (α × α)) : ℕ :=
  ∑ L ∈ (S.powersetCard (k + 1)).filter (Compat S k E), 2 ^ (cc E L - 1)

private theorem phi_nil (S : Finset α) (k : ℕ) :
    phi S k [] = S.card.choose (k + 1) * 2 ^ k := by
  classical
  rw [phi, Finset.filter_true_of_mem fun _ hL => ⟨by simp [Acyclic], hL, by simp⟩]
  calc ∑ L ∈ S.powersetCard (k + 1), 2 ^ (cc [] L - 1)
      = ∑ _ ∈ S.powersetCard (k + 1), 2 ^ k := Finset.sum_congr rfl fun L hL => by
        rw [cc_nil, (Finset.mem_powersetCard.mp hL).2, Nat.add_sub_cancel]
    _ = S.card.choose (k + 1) * 2 ^ k := by simp

/-- When `L` is downward-closed in `E`, every directed path in `E` ending in `L` stays inside `L`,
so directed reachability between two elements of `L` implies undirected reachability inside `L`. -/
private theorem undirReach_of_reaches_down {E : List (α × α)} {L : Finset α}
    (hdown : ∀ u v, (u, v) ∈ E → v ∈ L → u ∈ L) {a b : α} (hb : b ∈ L) (h : Reaches E a b) :
    a ∈ L ∧ UndirReach E L a b := by
  induction h with
  | refl => exact ⟨hb, .refl⟩
  | @tail c d hac hcd ih =>
    have hcL : c ∈ L := hdown c d hcd hb
    obtain ⟨haL, hreach⟩ := ih hcL
    exact ⟨haL, hreach.tail ⟨hcL, hb, .inl hcd⟩⟩

/-- Every term of `phi S k E` is covered by the sum of the two child potentials for any distinct
`a, b ∈ S`. -/
private theorem phi_le_add (S : Finset α) (k : ℕ) (E : List (α × α)) {a b : α}
    (hab : a ≠ b) :
    phi S k E ≤ phi S k ((a, b) :: E) + phi S k ((b, a) :: E) := by
  classical
  simp only [phi, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun L hL => ?_
  by_cases hcompat : Compat S k E L
  swap
  · simp [hcompat]
  simp only [hcompat, ↓reduceIte]
  obtain ⟨hE, _, hdown⟩ := hcompat
  have hcomp_cons (x y : α) (hnyx : ¬ Reaches E y x) (hxy_down : y ∈ L → x ∈ L) :
      Compat S k ((x, y) :: E) L :=
    ⟨acyclic_cons_iff.mpr ⟨hE, hnyx⟩, hL, fun u v huv hvL => by grind⟩
  by_cases hmerge : a ∈ L ∧ b ∈ L ∧ ¬ UndirReach E L a b
  · obtain ⟨haL, hbL, hreach⟩ := hmerge
    have hc1 := hcomp_cons a b (fun h => hreach (undirReach_symm
      (undirReach_of_reaches_down hdown haL h).2)) fun _ => haL
    have hc2 := hcomp_cons b a (fun h => hreach (undirReach_of_reaches_down hdown hbL h).2)
      fun _ => hbL
    obtain ⟨htwo, hcc1⟩ := cc_cons_of_not_reach haL hbL hreach
    obtain ⟨_, hcc2⟩ := cc_cons_of_not_reach hbL haL (mt undirReach_symm hreach)
    simp only [hc1, hc2, ↓reduceIte, hcc1, hcc2, Nat.sub_sub]
    rw [show cc E L - 1 = (cc E L - 2) + 1 by omega, pow_succ, Nat.mul_two]
  · have hcc : a ∈ L → b ∈ L → UndirReach E L a b := by grind
    by_cases h1 : ¬ Reaches E b a ∧ (b ∈ L → a ∈ L)
    · simp [hcomp_cons a b h1.1 h1.2, cc_cons_eq hcc]
    · have hdown' {u v} (hv : v ∈ L) (h : Reaches E u v) : u ∈ L :=
        (undirReach_of_reaches_down hdown hv h).1
      have h2 : Compat S k ((b, a) :: E) L := hcomp_cons b a
        (fun hab' => h1 ⟨fun hba => hab (acyclic_not_antisymm hE hab' hba),
          fun hbL => hdown' hbL hab'⟩)
        (fun haL => by_contra fun hnb => h1
          ⟨fun hba => hnb (hdown' haL hba), fun hb => (hnb hb).elim⟩)
      simp [h2, cc_cons_eq fun hb ha => undirReach_symm (hcc ha hb)]

/-- Two linear orders extending `E` answer a comparison `c ≤ d` alike when `E` decides it, that is,
whenever `c` and `d` are distinct elements of `S`. -/
private theorem Extends.rel_iff {S : Finset α} {r₀ : α → α → Prop} {E : List (α × α)}
    {r s : α → α → Prop} (hr : Extends S r₀ E r) (hs : Extends S r₀ E s) {c d : α}
    (hcd : c ∈ S → d ∈ S → c ≠ d → (c, d) ∈ E ∨ (d, c) ∈ E) : r c d ↔ s c d := by
  obtain ⟨_, hE1, hS1, hC1⟩ := hr
  obtain ⟨_, hE2, hS2, hC2⟩ := hs
  have hlt (h1 : r d c) (h2 : s d c) (hne : c ≠ d) : r c d ↔ s c d :=
    iff_of_false (fun h => hne (antisymm h h1)) (fun h => hne (antisymm h h2))
  by_cases hc : c ∈ S <;> by_cases hd : d ∈ S
  · by_cases hne : c = d
    · exact hne ▸ iff_of_true (refl_of r c) (refl_of s c)
    · exact (hcd hc hd hne).elim (fun h => iff_of_true (hE1 _ _ h).2 (hE2 _ _ h).2)
        fun h => hlt (hE1 _ _ h).2 (hE2 _ _ h).2 hne
  · exact iff_of_true (hS1 c hc d hd) (hS2 c hc d hd)
  · exact hlt (hS1 d hd c hc) (hS2 d hd c hc) fun h => hc (h ▸ hd)
  · exact (hC1 c hc d hd).trans (hC2 c hc d hd).symm

/-- A positive potential leaves a compatible subset, hence a linear order extending `E`. -/
private theorem exists_extends_of_phi_pos {S : Finset α} {k : ℕ} {r₀ : α → α → Prop}
    [IsLinearOrder α r₀] {E : List (α × α)} (hES : ∀ u v, (u, v) ∈ E → u ∈ S ∧ v ∈ S ∧ u ≠ v)
    (hpos : 0 < phi S k E) : ∃ r, Extends S r₀ E r := by
  classical
  obtain ⟨L, hL⟩ := Finset.nonempty_of_sum_ne_zero hpos.ne'
  obtain ⟨hE, hLP, hdown⟩ := (Finset.mem_filter.mp hL).2
  exact (exists_extends_split hE hES (Finset.mem_powersetCard.mp hLP).1 hdown).imp fun _ h => h.1

/-- Fussenegger–Gabow adversary invariant on input set `S` and rank `k`: the current order `r`
extends a list `E` of strict comparisons within `S` deciding every comparison of the transcript `T`
between distinct elements of `S`, and each answer has kept at least half of the potential. -/
private def FGInv (S : Finset α) (k : ℕ) (r₀ r : α → α → Prop) (T : List (α × α)) : Prop :=
  ∃ E : List (α × α), (∀ u v, (u, v) ∈ E → u ∈ S ∧ v ∈ S ∧ u ≠ v) ∧ Extends S r₀ E r ∧
    (∀ c d, (c, d) ∈ T → c ∈ S → d ∈ S → c ≠ d → (c, d) ∈ E ∨ (d, c) ∈ E) ∧
    0 < phi S k E ∧ phi S k [] ≤ 2 ^ T.length * phi S k E

/-- The Fussenegger–Gabow adversary answers a comparison between distinct elements of `S` by the
orientation keeping at least half of the potential, and every other comparison as before. -/
private theorem fgInv_step {S : Finset α} {k : ℕ} {r₀ r : α → α → Prop} [IsLinearOrder α r₀]
    {T : List (α × α)} (hinv : FGInv S k r₀ r T) (a b : α) :
    ∃ s, IsLinearOrder α s ∧ (∀ c d, (c, d) ∈ T → (r c d ↔ s c d)) ∧
      FGInv S k r₀ s (T ++ [(a, b)]) := by
  obtain ⟨E, hES, hExt, hTE, hpos, hbound⟩ := hinv
  by_cases hinside : a ∈ S ∧ b ∈ S ∧ a ≠ b
  · obtain ⟨haS, hbS, hab⟩ := hinside
    obtain ⟨x, y, hxS, hyS, hxy, hpair, hhalf⟩ : ∃ x y, x ∈ S ∧ y ∈ S ∧ x ≠ y ∧
        ((a, b) = (x, y) ∨ (b, a) = (x, y)) ∧ phi S k E ≤ 2 * phi S k ((x, y) :: E) := by
      have := phi_le_add S k E hab
      by_cases h : phi S k ((b, a) :: E) ≤ phi S k ((a, b) :: E)
      · exact ⟨a, b, haS, hbS, hab, .inl rfl, by omega⟩
      · exact ⟨b, a, hbS, haS, hab.symm, .inr rfl, by omega⟩
    have hES' : ∀ u v, (u, v) ∈ (x, y) :: E → u ∈ S ∧ v ∈ S ∧ u ≠ v := by grind
    obtain ⟨s, hs⟩ := exists_extends_of_phi_pos (k := k) (r₀ := r₀) hES' (by omega)
    have hsE : Extends S r₀ E s :=
      ⟨hs.1, fun u v huv => hs.2.1 u v (List.mem_cons_of_mem _ huv), hs.2.2⟩
    refine ⟨s, hs.1, fun c d hcd => hExt.rel_iff hsE (hTE c d hcd), _, hES', hs, by grind,
      by omega, ?_⟩
    rw [List.length_append, List.length_singleton, pow_succ, Nat.mul_assoc]
    exact hbound.trans (Nat.mul_le_mul_left _ hhalf)
  · refine ⟨r, hExt.1, fun _ _ _ => Iff.rfl, E, hES, hExt, by grind, hpos, ?_⟩
    rw [List.length_append, List.length_singleton, pow_succ, Nat.mul_assoc]
    exact hbound.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ two_pos))

/-- One-sided Fussenegger–Gabow bound: `k + ⌈log₂ (n.choose (k + 1))⌉` comparisons. -/
private theorem fusseneggerGabow_left {xs : List α} {k : ℕ}
    {p : FreeM (LEQuery α) (Option α)} (hp : SelectsRankOn xs k p) (hxs : xs.Nodup)
    (hk : k < xs.length) :
    ∃ f : α → α → Bool, IsLinearOrder α (fun a b => f a b = true) ∧
      k + Nat.clog 2 (xs.length.choose (k + 1)) ≤ p.countQueries (LEQuery.oracleOf f) := by
  classical
  let S := xs.toFinset
  have hScard : S.card = xs.length := List.toFinset_card_of_nodup hxs
  obtain ⟨r₀, hr₀⟩ := exists_linearOrder α
  have hpos₀ : 0 < phi S k [] := by
    rw [phi_nil, hScard]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.two_pow_pos k)
  obtain ⟨rinit, hinit⟩ := exists_extends_of_phi_pos (r₀ := r₀) (E := []) (by simp) hpos₀
  -- Run the adversary to obtain one order `f` and the comparisons `E` it committed to.
  obtain ⟨f, hf, E, hES, hExt, hTE, hpos, hbound⟩ := LEQuery.exists_adversary_run_from p
    (FGInv S k r₀) rinit hinit.1 ⟨[], by simp, hinit, by simp, hpos₀, by simp⟩
    fun _ _ _ hT a b => fgInv_step hT a b
  let r : α → α → Prop := fun a b => f a b = true
  let oracle : {ι : Type} → LEQuery α ι → ι := LEQuery.oracleOf f
  set T := LEQuery.queriedPairs oracle p
  obtain ⟨m, hm, -⟩ := hp r oracle fun a b => by simp [oracle, r]
  -- Every compatible `L` equals `S.filter (Reaches E · m)` and has `cc E L = 1`.
  have huniq : ∀ L ∈ (S.powersetCard (k + 1)).filter (Compat S k E),
      L = S.filter (Reaches E · m) ∧ cc E L = 1 := by
    intro L hL
    obtain ⟨hEL, hLP, hdown⟩ := (Finset.mem_filter.mp hL).2
    obtain ⟨hLS, hLcard⟩ := Finset.mem_powersetCard.mp hLP
    obtain ⟨rL, hExtL, hsplit⟩ := exists_extends_split (r₀ := r₀) hEL hES hLS hdown
    have := hExtL.1
    -- `rL` answers every comparison of the run as `f` does, so it drives `p` along the same path.
    let oracleL : {ι : Type} → LEQuery α ι → ι := LEQuery.oracleOf fun a b => decide (rL a b)
    have hagree a b (h : (a, b) ∈ T) : oracle (.le a b) = oracleL (.le a b) :=
      Bool.eq_iff_iff.mpr <| by
        simpa only [oracle, oracleL, LEQuery.oracleOf, decide_eq_true_eq] using
          hExt.rel_iff hExtL (hTE a b h)
    obtain ⟨m', hm', hstat, hlo, -⟩ := hp.observedPaths hxs rL oracleL (fun _ _ => rfl)
    obtain rfl : m = m' := Option.some.inj <| by
      rwa [LEQuery.eval_eq_of_agree _ _ p hagree, hm] at hm'
    rw [LEQuery.queriedPairs_eq_of_agree _ _ p hagree] at hlo
    have hmS : m ∈ S := List.mem_toFinset.mpr hstat.mem
    -- Every `x ∈ L` satisfies `rL x m`, and `m ∈ L` since otherwise all `k + 1` keys of `L` would
    -- lie strictly below `m`.
    have hL_le : ∀ x ∈ L, rL x m := fun x =>
      mem_of_card_le_card_filter hsplit (fun _ _ => _root_.trans)
        (by rw [hLcard, hxs.card_eq_countP]; exact hstat.lt_countP_le)
    have hmL : m ∈ L := by
      by_contra hmnotL
      have hsub : L ⊆ S.filter (fun z => z ≠ m ∧ rL z m) := fun x hxL =>
        Finset.mem_filter.mpr ⟨hLS hxL, fun h => hmnotL (h ▸ hxL), hL_le x hxL⟩
      have : (S.filter fun z => z ≠ m ∧ rL z m).card = k :=
        (card_lt_and_gt_of_isOrderStatistic hxs hstat).1
      finset_card
    -- Every `x ∈ L` has an observed path to `m` in `T`, hence a directed path in `E`.
    have hstep_E : ∀ {u v}, SecondMin.ObservedBefore rL T u v → rL v m → (u, v) ∈ E := by
      intro u v ⟨hne, huv, hT⟩ hvm
      have hvS := mem_of_rel_of_mem hExtL.2.2.1 hmS hvm
      have huS := mem_of_rel_of_mem hExtL.2.2.1 hvS huv
      have hmem : (u, v) ∈ E ∨ (v, u) ∈ E :=
        hT.elim (fun h => hTE u v h huS hvS hne) fun h => (hTE v u h hvS huS hne.symm).symm
      exact hmem.resolve_right fun h => hne (antisymm huv (hExtL.2.1 v u h).2)
    have hreach_m : ∀ x ∈ L, Reaches E x m := fun x hxL => by
      have h := hlo x (List.mem_toFinset.mp (hLS hxL)) (hL_le x hxL)
      clear hxL
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => exact .refl
      | head huv hvm ih => exact .head (hstep_E huv (rel_of_reflTransGen_observedBefore hvm)) ih
    refine ⟨?_,
      cc_eq_one hmL fun x hxL => (undirReach_of_reaches_down hdown hmL (hreach_m x hxL)).2⟩
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun hxL => ⟨hLS hxL, hreach_m x hxL⟩,
      fun ⟨_, hxm⟩ => (undirReach_of_reaches_down hdown hmL hxm).1⟩
  have hleaf : phi S k E ≤ 1 := by
    rw [phi, Finset.sum_congr rfl (g := fun _ => 1) fun L hL => by simp [(huniq L hL).2],
      Finset.sum_const, Nat.nsmul_eq_mul, mul_one]
    exact Finset.card_le_one.mpr fun _ h₁ _ h₂ => (huniq _ h₁).1.trans (huniq _ h₂).1.symm
  -- Conclude from `n.choose (k + 1) * 2 ^ k = phi S k [] ≤ 2 ^ d * phi S k E ≤ 2 ^ d`.
  refine ⟨f, hf, ?_⟩
  rw [LEQuery.length_queriedPairs, phi_nil, hScard] at hbound
  set d := p.countQueries oracle
  have hbound' : xs.length.choose (k + 1) * 2 ^ k ≤ 2 ^ d :=
    hbound.trans ((Nat.mul_le_mul_left _ hleaf).trans_eq (Nat.mul_one _))
  have hkd : k ≤ d := (Nat.pow_le_pow_iff_right one_lt_two).mp
    ((Nat.le_mul_of_pos_left _ (Nat.choose_pos (by omega))).trans hbound')
  have := Nat.clog_le_of_le_pow (Nat.le_of_mul_le_mul_right
    (by rwa [← Nat.pow_add, Nat.sub_add_cancel hkd] :
      xs.length.choose (k + 1) * 2 ^ k ≤ 2 ^ (d - k) * 2 ^ k) (Nat.two_pow_pos k))
  omega

/-- **Fussenegger–Gabow comparison lower bound, per program.** For every comparison program
selecting zero-based rank `k < n` on a list of `n` distinct keys, some linear order forces at least
`max (k + ⌈log₂ (n.choose (k + 1))⌉) (n - 1 - k + ⌈log₂ (n.choose k)⌉)` comparisons
([FusseneggerGabow1979]). -/
theorem SelectsRankOn.exists_fusseneggerGabow_le_countQueries {xs : List α} {k : ℕ}
    {p : FreeM (LEQuery α) (Option α)} (hp : SelectsRankOn xs k p) (hxs : xs.Nodup)
    (hk : k < xs.length) :
    ∃ f : α → α → Bool, IsLinearOrder α (fun a b => f a b = true) ∧
      max (k + Nat.clog 2 (xs.length.choose (k + 1)))
        (xs.length - 1 - k + Nat.clog 2 (xs.length.choose k)) ≤
        p.countQueries (LEQuery.oracleOf f) := by
  by_cases hside : xs.length - 1 - k + Nat.clog 2 (xs.length.choose k) ≤
      k + Nat.clog 2 (xs.length.choose (k + 1))
  · obtain ⟨f, hf, hbound⟩ := fusseneggerGabow_left hp hxs hk
    exact ⟨f, hf, (Nat.max_eq_left hside).symm ▸ hbound⟩
  · obtain ⟨f, hf, hbound⟩ := fusseneggerGabow_left (hp.flip hxs) hxs (by omega)
    let g : α → α → Bool := fun a b => f b a
    have hg : IsLinearOrder α (fun a b => g a b = true) :=
      inferInstanceAs (IsLinearOrder α (Function.swap fun a b => f a b = true))
    rw [countQueries_flipQueries, show xs.length - 1 - k + 1 = xs.length - k by omega,
      Nat.choose_symm (by omega)] at hbound
    exact ⟨g, hg, (Nat.max_eq_right (le_of_not_ge hside)).symm ▸ hbound⟩

/-- **Fussenegger–Gabow comparison lower bound for an algorithm.** -/
theorem IsRankSelectAlg.exists_fusseneggerGabow_le_countQueries {rank : ℕ → ℕ}
    {alg : List α → FreeM (LEQuery α) (Option α)} (halg : IsRankSelectAlg rank alg)
    {xs : List α} (hxs : xs.Nodup) (hk : rank xs.length < xs.length) :
    ∃ f : α → α → Bool, IsLinearOrder α (fun a b => f a b = true) ∧
      max (rank xs.length + Nat.clog 2 (xs.length.choose (rank xs.length + 1)))
        (xs.length - 1 - rank xs.length + Nat.clog 2 (xs.length.choose (rank xs.length))) ≤
        (alg xs).countQueries (LEQuery.oracleOf f) :=
  (halg.correct xs hxs hk).exists_fusseneggerGabow_le_countQueries hxs hk

/-- **Fussenegger–Gabow lower bound**, as a `Cslib.Query.LowerBound` over an infinite type. -/
theorem IsRankSelectAlg.lowerBound_fusseneggerGabow_infinite [Infinite α] {rank : ℕ → ℕ}
    {alg : List α → FreeM (LEQuery α) (Option α)} (halg : IsRankSelectAlg rank alg) :
    LowerBound alg List.length (fun n =>
      if rank n < n then
        max (rank n + Nat.clog 2 (n.choose (rank n + 1)))
          (n - 1 - rank n + Nat.clog 2 (n.choose (rank n)))
      else 0) :=
  lowerBound_of_exists_oracle fun hxs hk => halg.exists_fusseneggerGabow_le_countQueries hxs hk

/-- **Optimality of `Cslib.Query.medianFive`.** Any comparison program selecting the median of
five distinct keys makes, on some linear order, at least as many comparisons as `medianFive`
makes on every oracle (namely `6`). -/
theorem SelectsRankOn.exists_medianFive_countQueries_le {x : Fin 5 → α}
    (hx : Function.Injective x) {p : FreeM (LEQuery α) (Option α)}
    (hp : SelectsRankOn [x 0, x 1, x 2, x 3, x 4] 2 p)
    (oracle : {ι : Type} → LEQuery α ι → ι) :
    ∃ f : α → α → Bool, IsLinearOrder α (fun a b => f a b = true) ∧
      (medianFive x).countQueries oracle ≤ p.countQueries (LEQuery.oracleOf f) := by
  have hnodup : ([x 0, x 1, x 2, x 3, x 4] : List α).Nodup := by
    have hfin : ([0, 1, 2, 3, 4] : List (Fin 5)).Nodup := by decide
    simpa [List.map] using hfin.map hx
  obtain ⟨f, hf, hbound⟩ := hp.exists_fusseneggerGabow_le_countQueries hnodup (by simp)
  refine ⟨f, hf, ?_⟩
  rw [medianFive_countQueries]
  exact le_trans (by decide : 6 ≤ max (2 + Nat.clog 2 ((5 : ℕ).choose 3))
    (5 - 1 - 2 + Nat.clog 2 ((5 : ℕ).choose 2))) hbound

end FusseneggerGabow

end Cslib.Query
