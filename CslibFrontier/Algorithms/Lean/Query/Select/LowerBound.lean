/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Query.Select.LowerBound.Certificate
public import CslibFrontier.Algorithms.Lean.Query.Select.Defs
public import CslibFrontier.Algorithms.Lean.Query.Select.MinMax.Basic
public import Cslib.Algorithms.Lean.Query.Bounds
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Algorithms.Lean.Query.Bounds.DistinctInputs
import CslibFrontier.Algorithms.Lean.Query.Select.Correctness
import CslibFrontier.Algorithms.Lean.Query.Sort.LEQuery.Adversary
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.SetTheory.Cardinal.Order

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
  have heval : (some <$> medianFive x).eval oracle =
      some ((xs.mergeSort fun a b => oracle (.le a b)).getD 2 (x 0)) := by
    rw [FreeM.eval_map, eval_medianFive r oracle horacle x]
  have hperm := mergeSort_perm oracle xs
  have hsorted := mergeSort_sorted r oracle horacle xs
  rw [eval_mergeSort] at hperm hsorted
  have hlen : (xs.mergeSort fun a b => oracle (.le a b)).length = 5 := by
    rw [hperm.length_eq]; rfl
  have hk : 2 < (xs.mergeSort fun a b => oracle (.le a b)).length := by omega
  refine ⟨_, heval, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact List.isOrderStatistic_getElem_of_perm hperm hsorted hk

/-! ## Shared linear-order helpers -/

/-- Order `α` lexicographically by a `ℕ`-valued tier first and by `r` within each tier. -/
private def tierOrder (tier : α → ℕ) (r : α → α → Prop) (a b : α) : Prop :=
  tier a < tier b ∨ (tier a = tier b ∧ r a b)

private theorem isLinearOrder_tierOrder (tier : α → ℕ) (r : α → α → Prop) [IsLinearOrder α r] :
    IsLinearOrder α (tierOrder tier r) where
  refl a := Or.inr ⟨rfl, refl_of r a⟩
  trans a b c hab hbc := by
    unfold tierOrder at hab hbc ⊢
    rcases hab with hab | ⟨hab, hrab⟩ <;> rcases hbc with hbc | ⟨hbc, hrbc⟩
    · exact Or.inl (hab.trans hbc)
    · exact Or.inl (hbc ▸ hab)
    · exact Or.inl (hab.symm ▸ hbc)
    · exact Or.inr ⟨hab.trans hbc, _root_.trans hrab hrbc⟩
  antisymm a b hab hba := by
    unfold tierOrder at hab hba
    rcases hab with hab | ⟨_, hrab⟩ <;> rcases hba with hba | ⟨_, hrba⟩
    · omega
    · omega
    · omega
    · exact antisymm hrab hrba
  total a b := by
    unfold tierOrder
    rcases lt_trichotomy (tier a) (tier b) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact (total_of r a b).imp (fun hr => Or.inr ⟨h, hr⟩) fun hr => Or.inr ⟨h.symm, hr⟩
    · exact Or.inr (Or.inl h)

/-- Every type admits a linear order, returned without leaking a `LinearOrder` instance into the
caller's `DecidableEq` synthesis. -/
private theorem exists_linearOrder (α : Type) : ∃ r : α → α → Prop, IsLinearOrder α r := by
  let lo := (exists_wellFoundedLT α).choose
  refine ⟨lo.le, ?_⟩
  exact
    { refl := lo.le_refl
      trans := @lo.le_trans
      antisymm := @lo.le_antisymm
      total := lo.le_total }

private theorem filter_le_eq_insert_filter_lt [DecidableEq α] {S : Finset α}
    (r : α → α → Prop) [IsLinearOrder α r] [DecidableRel r] {m : α} (hm : m ∈ S) :
    S.filter (fun z => r z m) = insert m (S.filter fun z => ¬ r m z) := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨hzS, hzm⟩
    exact (eq_or_ne z m).imp_right fun hne => ⟨hzS, fun hmz => hne (antisymm hzm hmz)⟩
  · rintro (hzm | ⟨hzS, hnmz⟩)
    · exact ⟨hzm ▸ hm, hzm ▸ refl_of r m⟩
    · exact ⟨hzS, (total_of r m z).resolve_left hnmz⟩

/-! ## General-rank adversary lower bound: `n - 1 + min k (n - 1 - k)` -/

section Adversary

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
    L.card ≤ (T.filter fun q => decide ((q.1 ∈ L ∧ q.2 ∈ H) ∨ (q.2 ∈ L ∧ q.1 ∈ H))).length ∧
    H.card ≤ (T.filter fun q => decide ((q.1 ∈ L ∧ q.2 ∈ H) ∨ (q.2 ∈ L ∧ q.1 ∈ H))).length ∧
    (L.card < k → H.card < S.card - 1 - k →
      ∀ c d, (c, d) ∈ T → c ∈ S → d ∈ S → c ≠ d → c ∈ L ∪ H ∧ d ∈ L ∪ H)

private theorem length_filter_mono {β : Type*} (l : List β) (p q : β → Bool)
    (hpq : ∀ x, p x = true → q x = true) : (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases hp : p x
    · cases hq : q x <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
    · simp only [hpq x hp, ↓reduceIte, List.length_cons]; omega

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
    let s := tierOrder tier r
    IsLinearOrder α s ∧ (∀ c d, (c, d) ∈ T → (r c d ↔ s c d)) ∧
      (∀ x ∈ L', ∀ y ∈ S \ L', s x y) ∧
      (∀ x ∈ S \ H', ∀ y ∈ H', s x y) ∧
      (∀ x ∈ S, ∀ z ∉ S, s x z) := by
  intro tier s
  have htierL' : ∀ x ∈ L', tier x = 0 := fun x hx => by simp [tier, hx]
  have htierH' : ∀ x ∈ H', tier x = 2 := fun x hx => by
    have hnotL' : x ∉ L' := Finset.disjoint_right.mp hdisj' hx
    simp [tier, hnotL', hx]
  have htierU' : ∀ x ∈ S, x ∉ L' → x ∉ H' → tier x = 1 := fun x hx h1 h2 => by
    simp [tier, hx, h1, h2]
  have htierOut : ∀ z ∉ S, tier z = 3 := fun z hz => by
    have h1 : z ∉ L' := fun h => hz (hL'S h)
    have h2 : z ∉ H' := fun h => hz (hH'S h)
    simp [tier, hz, h1, h2]
  refine ⟨isLinearOrder_tierOrder tier r, ?_, ?_, ?_, ?_⟩
  · intro c d hcd
    rcases eq_or_ne c d with rfl | hne
    · have := isLinearOrder_tierOrder tier r
      exact ⟨fun _ => refl_of s c, fun _ => refl_of r c⟩
    by_cases hcS : c ∈ S <;> by_cases hdS : d ∈ S
    · obtain ⟨hcLH, hdLH⟩ := hT c d hcd hcS hdS hne
      rcases Finset.mem_union.mp hcLH with hcL | hcH <;>
        rcases Finset.mem_union.mp hdLH with hdL | hdH
      · simp [s, tierOrder, htierL' c (hLL' hcL), htierL' d (hLL' hdL)]
      · have hdnotL : d ∉ L := fun h =>
          Finset.disjoint_left.mp hdisj' (hLL' h) (hHH' hdH)
        have hrcd : r c d := hLlt c hcL d (Finset.mem_sdiff.mpr ⟨hdS, hdnotL⟩)
        simp [s, tierOrder, htierL' c (hLL' hcL), htierH' d (hHH' hdH), hrcd]
      · have hcnotL : c ∉ L := fun h =>
          Finset.disjoint_left.mp hdisj' (hLL' h) (hHH' hcH)
        have hrdc : r d c := hLlt d hdL c (Finset.mem_sdiff.mpr ⟨hcS, hcnotL⟩)
        have hnrcd : ¬ r c d := fun h => hne (antisymm h hrdc)
        simp [s, tierOrder, htierH' c (hHH' hcH), htierL' d (hLL' hdL), hnrcd]
      · simp [s, tierOrder, htierH' c (hHH' hcH), htierH' d (hHH' hdH)]
    · have hrcd : r c d := hSlt c hcS d hdS
      have htc : tier c ≤ 2 := by
        simp only [tier]; split_ifs <;> omega
      have htd : tier d = 3 := htierOut d hdS
      simp [s, tierOrder, hrcd, show tier c < tier d by omega]
    · have hrdc : r d c := hSlt d hdS c hcS
      have hnrcd : ¬ r c d := fun h => hne (antisymm h hrdc)
      have htc : tier c = 3 := htierOut c hcS
      have htd : tier d ≤ 2 := by
        simp only [tier]; split_ifs <;> omega
      simp [s, tierOrder, hnrcd, show ¬ tier c < tier d by omega, show tier c ≠ tier d by omega]
    · simp [s, tierOrder, htierOut c hcS, htierOut d hdS]
  · intro x hx y hy
    obtain ⟨hyS, hynL'⟩ := Finset.mem_sdiff.mp hy
    have htx : tier x = 0 := htierL' x hx
    have hty : 1 ≤ tier y := by
      simp only [tier, hynL', ↓reduceIte, hyS]; split_ifs <;> omega
    exact Or.inl (by omega)
  · intro x hx y hy
    obtain ⟨hxS, hxnH'⟩ := Finset.mem_sdiff.mp hx
    have htx : tier x ≤ 1 := by
      simp only [tier, hxnH', ↓reduceIte, hxS]; split_ifs <;> omega
    have hty : tier y = 2 := htierH' y hy
    exact Or.inl (by omega)
  · intro x hx z hz
    have htx : tier x ≤ 2 := by simp only [tier]; split_ifs <;> omega
    have htz : tier z = 3 := htierOut z hz
    exact Or.inl (by omega)

open Classical in
private theorem adv_step (S : Finset α) (k : ℕ) (r : α → α → Prop) [IsLinearOrder α r]
    (T : List (α × α)) (hinv : AdvInv S k r T) (a b : α) :
    ∃ s, IsLinearOrder α s ∧ (∀ c d, (c, d) ∈ T → (r c d ↔ s c d)) ∧
      AdvInv S k s (T ++ [(a, b)]) := by
  obtain ⟨L, H, hLS, hHS, hdisj, hLk, hHk, hLlt, hHlt, hSlt, hLc, hHc, hU⟩ := hinv
  let cross (L₁ H₁ : Finset α) (q : α × α) : Bool :=
    decide ((q.1 ∈ L₁ ∧ q.2 ∈ H₁) ∨ (q.2 ∈ L₁ ∧ q.1 ∈ H₁))
  -- Keep `(r, L, H)` unchanged whenever the query does not need a fresh `U` assignment.
  have keep (hguard : L.card < k → H.card < S.card - 1 - k →
      a ∈ S → b ∈ S → a ≠ b → a ∈ L ∪ H ∧ b ∈ L ∪ H) :
      ∃ s, IsLinearOrder α s ∧ (∀ c d, (c, d) ∈ T → (r c d ↔ s c d)) ∧
        AdvInv S k s (T ++ [(a, b)]) := by
    refine ⟨r, inferInstance, fun _ _ _ => Iff.rfl, L, H, hLS, hHS, hdisj, hLk, hHk, hLlt, hHlt,
      hSlt, ?_, ?_, ?_⟩
    · simp only [List.filter_append, List.length_append]; omega
    · simp only [List.filter_append, List.length_append]; omega
    · intro h1 h2 c d hcd hcS hdS hne
      rcases List.mem_append.mp hcd with hcd | hcd
      · exact hU h1 h2 c d hcd hcS hdS hne
      · rcases Prod.mk.inj (List.mem_singleton.mp hcd) with ⟨rfl, rfl⟩
        exact hguard h1 h2 hcS hdS hne
  by_cases hfull : ¬ (L.card < k ∧ H.card < S.card - 1 - k)
  · exact keep fun h1 h2 _ _ _ => (hfull ⟨h1, h2⟩).elim
  push Not at hfull
  by_cases hact : a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ ¬ (a ∈ L ∪ H ∧ b ∈ L ∪ H)
  swap
  · exact keep fun _ _ haS hbS hab => by
      by_contra hnot; exact hact ⟨haS, hbS, hab, hnot⟩
  obtain ⟨haS, hbS, hab, hnotboth⟩ := hact
  obtain ⟨hLk_lt, hHk_lt⟩ := hfull
  -- Helper to commit `L'` and `H'` when `(a, b)` becomes a crossing query between `L'` and `H'`.
  have commit (L' H' : Finset α) (hL'S : L' ⊆ S) (hH'S : H' ⊆ S) (hdisj' : Disjoint L' H')
      (hLL' : L ⊆ L') (hHH' : H ⊆ H') (hL'k : L'.card ≤ k) (hH'k : H'.card ≤ S.card - 1 - k)
      (hL'step : L'.card ≤ L.card + 1) (hH'step : H'.card ≤ H.card + 1)
      (hab_cross : (a ∈ L' ∧ b ∈ H') ∨ (b ∈ L' ∧ a ∈ H')) :
      ∃ s, IsLinearOrder α s ∧ (∀ c d, (c, d) ∈ T → (r c d ↔ s c d)) ∧
        AdvInv S k s (T ++ [(a, b)]) := by
    obtain ⟨hs, hkeep, hL'lt, hH'lt, hS'lt⟩ :=
      adv_rebalance hL'S hH'S hdisj' hLL' hHH' hLlt hSlt (hU hLk_lt hHk_lt)
    have hmono : (T.filter (cross L H)).length ≤ (T.filter (cross L' H')).length := by
      apply length_filter_mono
      intro q hq
      simp only [cross, decide_eq_true_eq] at hq ⊢
      exact hq.imp (fun ⟨h1, h2⟩ => ⟨hLL' h1, hHH' h2⟩) fun ⟨h1, h2⟩ => ⟨hLL' h1, hHH' h2⟩
    have hnew : ((T ++ [(a, b)]).filter (cross L' H')).length =
        (T.filter (cross L' H')).length + 1 := by
      simp [List.filter_append, cross, hab_cross]
    change L.card ≤ (T.filter (cross L H)).length at hLc
    change H.card ≤ (T.filter (cross L H)).length at hHc
    refine ⟨_, hs, hkeep, L', H', hL'S, hH'S, hdisj', hL'k, hH'k, hL'lt, hH'lt, hS'lt,
      by change L'.card ≤ ((T ++ [(a, b)]).filter (cross L' H')).length; omega,
      by change H'.card ≤ ((T ++ [(a, b)]).filter (cross L' H')).length; omega, ?_⟩
    intro _ _ c d hcd hcS hdS hne
    rcases List.mem_append.mp hcd with hcd | hcd
    · obtain ⟨hc, hd⟩ := hU hLk_lt hHk_lt c d hcd hcS hdS hne
      exact ⟨Finset.union_subset_union hLL' hHH' hc, Finset.union_subset_union hLL' hHH' hd⟩
    · rcases Prod.mk.inj (List.mem_singleton.mp hcd) with ⟨rfl, rfl⟩
      rcases hab_cross with ⟨haL', hbH'⟩ | ⟨hbL', haH'⟩
      · exact ⟨Finset.mem_union_left _ haL', Finset.mem_union_right _ hbH'⟩
      · exact ⟨Finset.mem_union_right _ haH', Finset.mem_union_left _ hbL'⟩
  by_cases haLH : a ∈ L ∪ H
  · have hbLH : b ∉ L ∪ H := fun hb => hnotboth ⟨haLH, hb⟩
    have hbL : b ∉ L := fun h => hbLH (Finset.mem_union_left _ h)
    have hbH : b ∉ H := fun h => hbLH (Finset.mem_union_right _ h)
    rcases Finset.mem_union.mp haLH with haL | haH
    · -- `a ∈ L, b ∈ U`: move `b` into `H`.
      exact commit L (insert b H) hLS (Finset.insert_subset hbS hHS)
        (Finset.disjoint_insert_right.mpr ⟨hbL, hdisj⟩) Finset.Subset.rfl (Finset.subset_insert _ _)
        hLk (by rw [Finset.card_insert_of_notMem hbH]; omega) (by omega)
        (by rw [Finset.card_insert_of_notMem hbH])
        (Or.inl ⟨haL, Finset.mem_insert_self _ _⟩)
    · -- `a ∈ H, b ∈ U`: move `b` into `L`.
      exact commit (insert b L) H (Finset.insert_subset hbS hLS) hHS
        (Finset.disjoint_insert_left.mpr ⟨hbH, hdisj⟩) (Finset.subset_insert _ _) Finset.Subset.rfl
        (by rw [Finset.card_insert_of_notMem hbL]; omega) hHk
        (by rw [Finset.card_insert_of_notMem hbL]) (by omega)
        (Or.inr ⟨Finset.mem_insert_self _ _, haH⟩)
  · have haL : a ∉ L := fun h => haLH (Finset.mem_union_left _ h)
    have haH : a ∉ H := fun h => haLH (Finset.mem_union_right _ h)
    by_cases hbLH : b ∈ L ∪ H
    · rcases Finset.mem_union.mp hbLH with hbL | hbH
      · -- `a ∈ U, b ∈ L`: move `a` into `H`.
        exact commit L (insert a H) hLS (Finset.insert_subset haS hHS)
          (Finset.disjoint_insert_right.mpr ⟨haL, hdisj⟩) Finset.Subset.rfl
          (Finset.subset_insert _ _) hLk (by rw [Finset.card_insert_of_notMem haH]; omega)
          (by omega) (by rw [Finset.card_insert_of_notMem haH])
          (Or.inr ⟨hbL, Finset.mem_insert_self _ _⟩)
      · -- `a ∈ U, b ∈ H`: move `a` into `L`.
        exact commit (insert a L) H (Finset.insert_subset haS hLS) hHS
          (Finset.disjoint_insert_left.mpr ⟨haH, hdisj⟩) (Finset.subset_insert _ _)
          Finset.Subset.rfl (by rw [Finset.card_insert_of_notMem haL]; omega) hHk
          (by rw [Finset.card_insert_of_notMem haL]) (by omega)
          (Or.inl ⟨Finset.mem_insert_self _ _, hbH⟩)
    · -- `a ∈ U, b ∈ U`: move `a` into `L` and `b` into `H`.
      have hbL : b ∉ L := fun h => hbLH (Finset.mem_union_left _ h)
      have hbH : b ∉ H := fun h => hbLH (Finset.mem_union_right _ h)
      exact commit (insert a L) (insert b H) (Finset.insert_subset haS hLS)
        (Finset.insert_subset hbS hHS)
        (Finset.disjoint_insert_left.mpr
          ⟨by simp [hab, haH], Finset.disjoint_insert_right.mpr ⟨hbL, hdisj⟩⟩)
        (Finset.subset_insert _ _) (Finset.subset_insert _ _)
        (by rw [Finset.card_insert_of_notMem haL]; omega)
        (by rw [Finset.card_insert_of_notMem hbH]; omega)
        (by rw [Finset.card_insert_of_notMem haL])
        (by rw [Finset.card_insert_of_notMem hbH])
        (Or.inl ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩)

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
  let r₀ : α → α → Prop := tierOrder (fun x => if x ∈ S then 0 else 1) r_base
  have hr₀ : IsLinearOrder α r₀ := isLinearOrder_tierOrder _ _
  have hinit : AdvInv S k r₀ [] := by
    refine ⟨∅, ∅, Finset.empty_subset _, Finset.empty_subset _, Finset.disjoint_empty_left _,
      Nat.zero_le _, Nat.zero_le _, by simp, by simp, ?_, by simp, by simp, by simp⟩
    intro x hx z hz
    exact Or.inl (by simp [hx, hz])
  obtain ⟨f, hr, hinv⟩ := LEQuery.exists_adversary_run_from p (AdvInv S k) r₀ hr₀ hinit
    (fun r hr T hT a b => @adv_step α S k r hr T hT a b)
  refine ⟨f, hr, ?_⟩
  let r : α → α → Prop := fun a b => f a b = true
  let oracle : {ι : Type} → LEQuery α ι → ι := LEQuery.oracleOf f
  have horacle : ∀ a b, oracle (.le a b) = decide (r a b) := fun a b => by simp [oracle, r]
  obtain ⟨L, H, hLS, hHS, hdisj, hLk, hHk, hLlt, hHlt, hSlt, hLc, hHc, hU⟩ := hinv
  obtain ⟨m, hm, hstat, hlo, hhi⟩ := hp.observedPaths hxs r oracle horacle
  obtain ⟨m', hm', -, hcross_bound⟩ :=
    hp.length_sub_one_add_crossing_le_countQueries hxs r oracle horacle
  have hmm' : m = m' := Option.some.inj (hm.symm.trans hm')
  subst hmm'
  -- Step 1: At termination, either `L` or `H` reached its quota; otherwise an uncompared `u ∈ U`
  -- distinct from `m` would have no observed path to or from `m`.
  have hsat : L.card = k ∨ H.card = S.card - 1 - k := by
    by_contra hnot
    push Not at hnot
    have hLlt_k : L.card < k := lt_of_le_of_ne hLk hnot.1
    have hHlt_k : H.card < S.card - 1 - k := lt_of_le_of_ne hHk hnot.2
    have hUcard : 2 ≤ (S \ (L ∪ H)).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.union_subset hLS hHS),
        Finset.card_union_of_disjoint hdisj]
      omega
    have hUerase : 0 < ((S \ (L ∪ H)).erase m).card := by
      have := Finset.pred_card_le_card_erase (s := S \ (L ∪ H)) (a := m)
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hUerase
    obtain ⟨hum, huSdiff⟩ := Finset.mem_erase.mp hu
    obtain ⟨huS, huLH⟩ := Finset.mem_sdiff.mp huSdiff
    have hmS : m ∈ S := List.mem_toFinset.mpr hstat.mem
    rcases total_of r u m with hum_le | hmu_le
    · rcases Relation.ReflTransGen.cases_head (hlo u (List.mem_toFinset.mp huS) hum_le) with
        rfl | ⟨v, huv, hvm⟩
      · exact hum rfl
      · have hrv_m : r v m := rel_of_reflTransGen_observedBefore hvm
        have hvS : v ∈ S := by
          by_contra hvnot
          have hmv : r m v := hSlt m hmS v hvnot
          exact hvnot (antisymm hrv_m hmv ▸ hmS)
        obtain ⟨hne, -, hT | hT⟩ := huv
        · exact huLH (hU hLlt_k hHlt_k u v hT huS hvS hne).1
        · exact huLH (hU hLlt_k hHlt_k v u hT hvS huS hne.symm).2
    · rcases hhi u (List.mem_toFinset.mp huS) hmu_le with _ | ⟨hmv, hvu⟩
      · exact hum rfl
      · rename_i v
        have hvS : v ∈ S := by
          by_contra hvnot
          have huv : r u v := hSlt u huS v hvnot
          exact hvnot (antisymm hvu.2.1 huv ▸ huS)
        obtain ⟨hne, -, hT | hT⟩ := hvu
        · exact huLH (hU hLlt_k hHlt_k v u hT hvS huS hne).2
        · exact huLH (hU hLlt_k hHlt_k u v hT huS hvS hne.symm).1
  -- Step 2: Every element of `L` lies strictly below `m`, and every element of `H` strictly above.
  have hmS : m ∈ S := List.mem_toFinset.mpr hstat.mem
  have hL_below : ∀ x ∈ L, x ≠ m ∧ r x m := by
    intro x hxL
    have hnot_mx : ¬ r m x := by
      intro hmx
      have hsub : S.filter (fun z => ¬ r m z) ⊆ L.erase x := by
        intro z hz
        obtain ⟨hzS, hnmz⟩ := Finset.mem_filter.mp hz
        refine Finset.mem_erase.mpr ⟨fun hzx => hnmz (hzx ▸ hmx), ?_⟩
        by_contra hznotL
        exact hnmz (_root_.trans hmx (hLlt x hxL z (Finset.mem_sdiff.mpr ⟨hzS, hznotL⟩)))
      have hcard_lt : (S.filter fun z => ¬ r m z).card < k := by
        calc (S.filter fun z => ¬ r m z).card ≤ (L.erase x).card := Finset.card_le_card hsub
          _ = L.card - 1 := Finset.card_erase_of_mem hxL
          _ < k := by have := Finset.card_pos.mpr ⟨x, hxL⟩; omega
      have hge := hstat.lt_countP_le
      rw [← hxs.card_eq_countP, filter_le_eq_insert_filter_lt r hmS,
        Finset.card_insert_of_notMem (by simp [refl_of r m])] at hge
      omega
    exact ⟨fun h => hnot_mx (h ▸ refl_of r m), (total_of r m x).resolve_left hnot_mx⟩
  have hH_above : ∀ y ∈ H, y ≠ m ∧ r m y := by
    intro y hyH
    have hnot_ym : ¬ r y m := by
      intro hym
      have hsub : S.filter (fun z => ¬ r z m) ⊆ H.erase y := by
        intro z hz
        obtain ⟨hzS, hnzm⟩ := Finset.mem_filter.mp hz
        refine Finset.mem_erase.mpr ⟨fun hzy => hnzm (hzy ▸ hym), ?_⟩
        by_contra hznotH
        exact hnzm (_root_.trans (hHlt z (Finset.mem_sdiff.mpr ⟨hzS, hznotH⟩) y hyH) hym)
      have hcard_gt : (S.filter fun z => ¬ r z m).card < S.card - 1 - k := by
        calc (S.filter fun z => ¬ r z m).card ≤ (H.erase y).card := Finset.card_le_card hsub
          _ = H.card - 1 := Finset.card_erase_of_mem hyH
          _ < S.card - 1 - k := by have := Finset.card_pos.mpr ⟨y, hyH⟩; omega
      have hsum := xs.length_eq_countP_add_countP (fun z => decide (r z m))
      have hlt_le := hstat.countP_lt_le
      have hpart1 : xs.countP (fun z => decide (r z m)) ≤ k + 1 := by
        rw [← hxs.card_eq_countP, filter_le_eq_insert_filter_lt r hmS,
          Finset.card_insert_of_notMem (by simp [refl_of r m])]
        rw [← hxs.card_eq_countP] at hlt_le
        change (S.filter fun z => ¬ r m z).card ≤ k at hlt_le
        omega
      have hpart2 : xs.countP (fun a => decide ¬decide (r a m) = true) =
          (S.filter fun z => ¬ r z m).card := by
        rw [hxs.card_eq_countP]
        refine List.countP_congr fun z _ => by simp
      omega
    exact ⟨fun h => hnot_ym (h ▸ refl_of r m), (total_of r y m).resolve_left hnot_ym⟩
  -- Step 3: Every `L`-vs-`H` comparison strictly crosses `m`.
  change L.card ≤ ((LEQuery.queriedPairs oracle p).filter fun q =>
    decide ((q.1 ∈ L ∧ q.2 ∈ H) ∨ (q.2 ∈ L ∧ q.1 ∈ H))).length at hLc
  change H.card ≤ ((LEQuery.queriedPairs oracle p).filter fun q =>
    decide ((q.1 ∈ L ∧ q.2 ∈ H) ∨ (q.2 ∈ L ∧ q.1 ∈ H))).length at hHc
  have hcross_le :
      ((LEQuery.queriedPairs oracle p).filter fun q =>
        decide ((q.1 ∈ L ∧ q.2 ∈ H) ∨ (q.2 ∈ L ∧ q.1 ∈ H))).length ≤
      ((LEQuery.queriedPairs oracle p).filter fun q =>
        decide ((q.1 ≠ m ∧ r q.1 m ∧ q.2 ≠ m ∧ r m q.2) ∨
          (q.2 ≠ m ∧ r q.2 m ∧ q.1 ≠ m ∧ r m q.1))).length := by
    apply length_filter_mono
    intro q hq
    simp only [decide_eq_true_eq] at hq ⊢
    rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨h1a, h1b⟩ := hL_below q.1 h1
      obtain ⟨h2a, h2b⟩ := hH_above q.2 h2
      exact Or.inl ⟨h1a, h1b, h2a, h2b⟩
    · obtain ⟨h1a, h1b⟩ := hL_below q.2 h1
      obtain ⟨h2a, h2b⟩ := hH_above q.1 h2
      exact Or.inr ⟨h1a, h1b, h2a, h2b⟩
  have hmin_le : min k (xs.length - 1 - k) ≤
      ((LEQuery.queriedPairs oracle p).filter fun q =>
        decide ((q.1 ∈ L ∧ q.2 ∈ H) ∨ (q.2 ∈ L ∧ q.1 ∈ H))).length := by
    rcases hsat with hL_eq | hH_eq <;> omega
  change xs.length - 1 + min k (xs.length - 1 - k) ≤ p.countQueries oracle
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
      (fun n => if rank n < n then n - 1 + min (rank n) (n - 1 - rank n) else 0) := by
  apply LowerBound.of_nodup
  intro xs hxs
  by_cases hk : rank xs.length < xs.length
  · obtain ⟨f, -, h⟩ := halg.exists_adversary_le_countQueries hxs hk
    exact ⟨LEQuery.oracleOf f, by simpa [hk] using h⟩
  · exact ⟨LEQuery.oracleOf fun _ _ => true, by simp [hk]⟩

/-- **Median adversary lower bound**, as a `Cslib.Query.LowerBound` over an infinite type:
selecting the lower median of `n` elements requires at least `n - 1 + (n - 1) / 2 = ⌊3(n - 1)/2⌋`
comparisons. -/
theorem IsRankSelectAlg.lowerBound_median_adversary_infinite [Infinite α]
    {alg : List α → FreeM (LEQuery α) (Option α)}
    (halg : IsRankSelectAlg (fun n => (n - 1) / 2) alg) :
    LowerBound alg List.length (fun n => n - 1 + (n - 1) / 2) := by
  apply LowerBound.of_nodup
  intro xs hxs
  rcases eq_or_ne xs.length 0 with h0 | hpos
  · exact ⟨LEQuery.oracleOf fun _ _ => true, by simp [h0]⟩
  · have hk : (xs.length - 1) / 2 < xs.length := by omega
    obtain ⟨f, -, h⟩ := halg.exists_adversary_le_countQueries hxs hk
    have hmin : min ((xs.length - 1) / 2) (xs.length - 1 - (xs.length - 1) / 2) =
        (xs.length - 1) / 2 := by omega
    exact ⟨LEQuery.oracleOf f, hmin ▸ h⟩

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
  | refl => exact Or.inl .refl
  | tail _ hstep ih =>
    rcases List.mem_cons.mp hstep with heq | hmem
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rcases ih with hax | ⟨hax, _⟩
      · exact Or.inr ⟨hax, .refl⟩
      · exact Or.inr ⟨hax, .refl⟩
    · rcases ih with hac | ⟨hax, hyc⟩
      · exact Or.inl (hac.tail hmem)
      · exact Or.inr ⟨hax, hyc.tail hmem⟩

private theorem reaches_cons_mono {E : List (α × α)} {x y a b : α}
    (h : Reaches E a b) : Reaches ((x, y) :: E) a b := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (List.mem_cons_of_mem _ hs)

private theorem acyclic_cons_iff {E : List (α × α)} {x y : α} :
    Acyclic ((x, y) :: E) ↔ Acyclic E ∧ ¬ Reaches E y x := by
  constructor
  · intro h
    exact ⟨fun u v huv hvu => h u v (List.mem_cons_of_mem _ huv) (reaches_cons_mono hvu),
      fun hyx => h x y (List.mem_cons_self ..) (reaches_cons_mono hyx)⟩
  · rintro ⟨hE, hnyx⟩ u v huv hvu
    rcases List.mem_cons.mp huv with heq | hmem
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rcases reaches_cons hvu with h | ⟨h, _⟩ <;> exact hnyx h
    · rcases reaches_cons hvu with h | ⟨hvx, hyu⟩
      · exact hE u v hmem h
      · exact hnyx ((hyu.tail hmem).trans hvx)

private theorem acyclic_not_antisymm {E : List (α × α)} (hE : Acyclic E) {a b : α}
    (hab : Reaches E a b) (hba : Reaches E b a) : a = b := by
  rcases Relation.ReflTransGen.cases_head hab with rfl | ⟨c, hac, hcb⟩
  · rfl
  · exact (hE a c hac (hcb.trans hba)).elim

/-- Every nonempty finite subset of vertices has a minimal element under an acyclic edge list. -/
private theorem exists_minimal_of_acyclic (T : Finset α) (E : List (α × α))
    (hE : Acyclic E) (hne : T.Nonempty) :
    ∃ m ∈ T, ∀ u ∈ T, u ≠ m → ¬ Reaches E u m := by
  classical
  induction T using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, hmin⟩ := ih hs
      by_cases ham : Reaches E a m
      · refine ⟨a, Finset.mem_insert_self _ _, fun u hu hua hua' => ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | hus
        · exact hua rfl
        · by_cases hum : u = m
          · subst hum
            exact hua (acyclic_not_antisymm hE ham hua').symm
          · exact hmin u hus hum (hua'.trans ham)
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun u hu hum hum' => ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | hus
        · exact ham hum'
        · exact hmin u hus hum hum'
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact ⟨a, Finset.mem_singleton_self _, fun u hu hua => by
        simp [Finset.mem_singleton.mp hu] at hua⟩

/-- Topological sort of an acyclic edge list on a finite set `T`. -/
private theorem exists_linearExtension (T : Finset α) (E : List (α × α))
    (hE : Acyclic E) :
    ∃ r : α → α → Prop, IsLinearOrder α r ∧
      ∀ u v, u ∈ T → v ∈ T → (u, v) ∈ E → r u v := by
  classical
  induction hcard : T.card generalizing T with
  | zero =>
    obtain ⟨r₀, hr₀⟩ := exists_linearOrder α
    refine ⟨r₀, hr₀, fun u _ hu => ?_⟩
    rw [Finset.card_eq_zero.mp hcard] at hu
    exact (Finset.notMem_empty u hu).elim
  | succ n ih =>
    obtain ⟨m, hm, hmin⟩ := exists_minimal_of_acyclic T E hE (Finset.card_pos.mp (by omega))
    have herase_card : (T.erase m).card = n := by
      rw [Finset.card_erase_of_mem hm, hcard]; omega
    obtain ⟨r', hr', hord⟩ := ih (T.erase m) herase_card
    refine ⟨moveToBot r' m, isLinearOrder_moveToBot r' m, fun u v hu hv huv => ?_⟩
    rcases eq_or_ne u m with hum | hum
    · exact hum ▸ moveToBot_bot r' m v
    · rcases eq_or_ne v m with hvm | hvm
      · exact (hmin u hu hum (hvm ▸ Relation.ReflTransGen.single huv)).elim
      · exact moveToBot_iff.mpr (Or.inr ⟨hvm, hord u v (Finset.mem_erase.mpr ⟨hum, hu⟩)
          (Finset.mem_erase.mpr ⟨hvm, hv⟩) huv⟩)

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
  obtain ⟨rL, hrL, hordL⟩ := exists_linearExtension L E hE
  obtain ⟨rH, hrH, hordH⟩ := exists_linearExtension (S \ L) E hE
  let tier : α → ℕ := fun x => if x ∈ L then 0 else if x ∈ S then 1 else 2
  let r : α → α → Prop := fun a b =>
    tier a < tier b ∨
      (tier a = tier b ∧
        if a ∈ L then rL a b else if a ∈ S then rH a b else r₀ a b)
  have hr : IsLinearOrder α r :=
    { refl := fun a => Or.inr ⟨rfl, by split_ifs <;> exact refl_of _ a⟩
      trans := fun a b c hab hbc => by
        rcases hab with hab | ⟨hab, hrab⟩ <;> rcases hbc with hbc | ⟨hbc, hrbc⟩
        · exact Or.inl (hab.trans hbc)
        · exact Or.inl (hbc ▸ hab)
        · exact Or.inl (hab.symm ▸ hbc)
        · refine Or.inr ⟨hab.trans hbc, ?_⟩
          by_cases haL : a ∈ L
          · have hbL : b ∈ L := by
              by_contra h; simp only [tier, haL, h, ↓reduceIte] at hab; split_ifs at hab
            simp only [haL, hbL, ↓reduceIte] at hrab hrbc ⊢
            exact _root_.trans hrab hrbc
          · have hbL : b ∉ L := by
              intro h; simp only [tier, haL, h, ↓reduceIte] at hab; split_ifs at hab
            by_cases haS : a ∈ S
            · have hbS : b ∈ S := by
                by_contra h; simp only [tier, haL, hbL, haS, h, ↓reduceIte] at hab; omega
              simp only [haL, hbL, haS, hbS, ↓reduceIte] at hrab hrbc ⊢
              exact _root_.trans hrab hrbc
            · have hbS : b ∉ S := by
                intro h; simp only [tier, haL, hbL, haS, h, ↓reduceIte] at hab; omega
              simp only [haL, hbL, haS, hbS, ↓reduceIte] at hrab hrbc ⊢
              exact _root_.trans hrab hrbc
      antisymm := fun a b hab hba => by
        rcases hab with hab | ⟨hab, hrab⟩ <;> rcases hba with hba | ⟨hba, hrba⟩
        · omega
        · omega
        · omega
        · by_cases haL : a ∈ L
          · have hbL : b ∈ L := by
              by_contra h; simp only [tier, haL, h, ↓reduceIte] at hab; split_ifs at hab
            simp only [haL, hbL, ↓reduceIte] at hrab hrba
            exact antisymm hrab hrba
          · have hbL : b ∉ L := by
              intro h; simp only [tier, haL, h, ↓reduceIte] at hab; split_ifs at hab
            by_cases haS : a ∈ S
            · have hbS : b ∈ S := by
                by_contra h; simp only [tier, haL, hbL, haS, h, ↓reduceIte] at hab; omega
              simp only [haL, hbL, haS, hbS, ↓reduceIte] at hrab hrba
              exact antisymm hrab hrba
            · have hbS : b ∉ S := by
                intro h; simp only [tier, haL, hbL, haS, h, ↓reduceIte] at hab; omega
              simp only [haL, hbL, haS, hbS, ↓reduceIte] at hrab hrba
              exact antisymm hrab hrba
      total := fun a b => by
        rcases lt_trichotomy (tier a) (tier b) with h | h | h
        · exact Or.inl (Or.inl h)
        · by_cases haL : a ∈ L
          · have hbL : b ∈ L := by
              by_contra hn; simp only [tier, haL, hn, ↓reduceIte] at h; split_ifs at h
            exact (total_of rL a b).imp
              (fun hr => Or.inr ⟨h, by simp [haL, hr]⟩)
              fun hr => Or.inr ⟨h.symm, by simp [hbL, hr]⟩
          · have hbL : b ∉ L := by
              intro hn; simp only [tier, haL, hn, ↓reduceIte] at h; split_ifs at h
            by_cases haS : a ∈ S
            · have hbS : b ∈ S := by
                by_contra hn; simp only [tier, haL, hbL, haS, hn, ↓reduceIte] at h; omega
              exact (total_of rH a b).imp
                (fun hr => Or.inr ⟨h, by simp [haL, haS, hr]⟩)
                fun hr => Or.inr ⟨h.symm, by simp [hbL, hbS, hr]⟩
            · have hbS : b ∉ S := by
                intro hn; simp only [tier, haL, hbL, haS, hn, ↓reduceIte] at h; omega
              exact (total_of r₀ a b).imp
                (fun hr => Or.inr ⟨h, by simp [haL, haS, hr]⟩)
                fun hr => Or.inr ⟨h.symm, by simp [hbL, hbS, hr]⟩
        · exact Or.inr (Or.inl h) }
  refine ⟨r, ⟨hr, ?_, ?_, ?_⟩, ?_⟩
  · intro u v huv
    obtain ⟨huS, hvS, hne⟩ := hES u v huv
    refine ⟨hne, ?_⟩
    by_cases hvL : v ∈ L
    · have huL : u ∈ L := hdown u v huv hvL
      exact Or.inr ⟨by simp [tier, huL, hvL], by simp [huL, hordL u v huL hvL huv]⟩
    · by_cases huL : u ∈ L
      · exact Or.inl (by simp [tier, huL, hvL, hvS])
      · exact Or.inr ⟨by simp [tier, huL, hvL, huS, hvS],
          by simp [huL, huS, hordH u v (Finset.mem_sdiff.mpr ⟨huS, huL⟩)
            (Finset.mem_sdiff.mpr ⟨hvS, hvL⟩) huv]⟩
  · intro x hx z hz
    have hzL : z ∉ L := fun h => hz (hLS h)
    have htx : tier x ≤ 1 := by simp only [tier, hx]; split_ifs <;> omega
    have htz : tier z = 2 := by simp [tier, hzL, hz]
    exact Or.inl (by omega)
  · intro z₁ hz₁ z₂ hz₂
    have h1L : z₁ ∉ L := fun h => hz₁ (hLS h)
    have h2L : z₂ ∉ L := fun h => hz₂ (hLS h)
    simp [r, tier, h1L, h2L, hz₁, hz₂]
  · intro x hx y hy
    obtain ⟨hyS, hynL⟩ := Finset.mem_sdiff.mp hy
    exact Or.inl (by simp [tier, hx, hynL, hyS])

/-- Undirected reachability inside `L` along edges of `E` with both endpoints in `L`. -/
private def UndirReach (E : List (α × α)) (L : Finset α) (x y : α) : Prop :=
  Relation.ReflTransGen (fun a b => a ∈ L ∧ b ∈ L ∧ ((a, b) ∈ E ∨ (b, a) ∈ E)) x y

private theorem undirReach_symm {E : List (α × α)} {L : Finset α} {x y : α}
    (h : UndirReach E L x y) : UndirReach E L y x := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    exact (Relation.ReflTransGen.single ⟨hstep.2.1, hstep.1, hstep.2.2.symm⟩).trans ih

open Classical in
/-- The connected component of `x` in the undirected graph `(L, E ∩ (L × L))`. -/
private noncomputable def comp (E : List (α × α)) (L : Finset α) (x : α) : Finset α :=
  L.filter fun y => UndirReach E L x y

open Classical in
/-- The number of connected components of the undirected graph `(L, E ∩ (L × L))`. -/
private noncomputable def cc (E : List (α × α)) (L : Finset α) : ℕ :=
  (L.image (comp E L)).card

private theorem comp_eq_of_undirReach {E : List (α × α)} {L : Finset α} {x y : α}
    (h : UndirReach E L x y) : comp E L x = comp E L y := by
  classical
  ext z
  simp only [comp, Finset.mem_filter]
  exact ⟨fun ⟨hz, hxz⟩ => ⟨hz, (undirReach_symm h).trans hxz⟩,
    fun ⟨hz, hyz⟩ => ⟨hz, h.trans hyz⟩⟩

private theorem cc_nil (L : Finset α) : cc [] L = L.card := by
  classical
  unfold cc
  have hcomp : ∀ x ∈ L, comp [] L x = {x} := by
    intro x hx
    ext y
    simp only [comp, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h⟩
      rcases Relation.ReflTransGen.cases_head h with rfl | ⟨_, ⟨_, _, hmem⟩, _⟩
      · rfl
      · simp at hmem
    · rintro rfl
      exact ⟨hx, .refl⟩
  calc (L.image (comp [] L)).card
      = (L.image fun x => ({x} : Finset α)).card := by
        congr 1
        exact Finset.image_congr hcomp
    _ = L.card := Finset.card_image_of_injective L Finset.singleton_injective

private theorem cc_eq_one {E : List (α × α)} {L : Finset α} {m : α} (hm : m ∈ L)
    (hconn : ∀ x ∈ L, UndirReach E L x m) : cc E L = 1 := by
  classical
  unfold cc
  have himg : L.image (comp E L) = {L} := by
    ext C
    simp only [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨x, hx, rfl⟩
      ext y
      simp only [comp, Finset.mem_filter, and_iff_left_iff_imp]
      intro hy
      exact (hconn x hx).trans (undirReach_symm (hconn y hy))
    · rintro rfl
      refine ⟨m, hm, ?_⟩
      ext y
      simp only [comp, Finset.mem_filter, and_iff_left_iff_imp]
      intro hy
      exact undirReach_symm (hconn y hy)
  rw [himg, Finset.card_singleton]

private theorem undirReach_cons_iff {E : List (α × α)} {L : Finset α} {x y a b : α} :
    UndirReach ((x, y) :: E) L a b ↔
      UndirReach E L a b ∨
      (x ∈ L ∧ y ∈ L ∧
        ((UndirReach E L a x ∧ UndirReach E L y b) ∨
          (UndirReach E L a y ∧ UndirReach E L x b))) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl .refl
    | tail _ hstep ih =>
      obtain ⟨hcL, hdL, hmem | hmem⟩ := hstep
      · rcases List.mem_cons.mp hmem with heq | hE
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          rcases ih with hax | ⟨_, _, ⟨hax, _⟩ | ⟨hay, _⟩⟩
          · exact Or.inr ⟨hcL, hdL, Or.inl ⟨hax, .refl⟩⟩
          · exact Or.inr ⟨hcL, hdL, Or.inl ⟨hax, .refl⟩⟩
          · exact Or.inl hay
        · rcases ih with hac | ⟨hxL, hyL, ⟨hax, hyc⟩ | ⟨hay, hxc⟩⟩
          · exact Or.inl (hac.tail ⟨hcL, hdL, Or.inl hE⟩)
          · exact Or.inr ⟨hxL, hyL, Or.inl ⟨hax, hyc.tail ⟨hcL, hdL, Or.inl hE⟩⟩⟩
          · exact Or.inr ⟨hxL, hyL, Or.inr ⟨hay, hxc.tail ⟨hcL, hdL, Or.inl hE⟩⟩⟩
      · rcases List.mem_cons.mp hmem with heq | hE
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          rcases ih with hay | ⟨_, _, ⟨hax, _⟩ | ⟨hay, _⟩⟩
          · exact Or.inr ⟨hdL, hcL, Or.inr ⟨hay, .refl⟩⟩
          · exact Or.inl hax
          · exact Or.inr ⟨hdL, hcL, Or.inr ⟨hay, .refl⟩⟩
        · rcases ih with hac | ⟨hxL, hyL, ⟨hax, hyc⟩ | ⟨hay, hxc⟩⟩
          · exact Or.inl (hac.tail ⟨hcL, hdL, Or.inr hE⟩)
          · exact Or.inr ⟨hxL, hyL, Or.inl ⟨hax, hyc.tail ⟨hcL, hdL, Or.inr hE⟩⟩⟩
          · exact Or.inr ⟨hxL, hyL, Or.inr ⟨hay, hxc.tail ⟨hcL, hdL, Or.inr hE⟩⟩⟩
  · have hmono : ∀ {u v}, UndirReach E L u v → UndirReach ((x, y) :: E) L u v := by
      intro u v h
      induction h with
      | refl => exact .refl
      | tail _ hs ih =>
        exact ih.tail ⟨hs.1, hs.2.1, hs.2.2.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)⟩
    rintro (h | ⟨hxL, hyL, ⟨hax, hyb⟩ | ⟨hay, hxb⟩⟩)
    · exact hmono h
    · exact ((hmono hax).tail ⟨hxL, hyL, Or.inl (List.mem_cons_self ..)⟩).trans (hmono hyb)
    · exact ((hmono hay).tail ⟨hyL, hxL, Or.inr (List.mem_cons_self ..)⟩).trans (hmono hxb)

private theorem cc_cons_of_not_mem {E : List (α × α)} {L : Finset α} {x y : α}
    (h : x ∉ L ∨ y ∉ L) : cc ((x, y) :: E) L = cc E L := by
  classical
  have hiff (a b : α) : UndirReach ((x, y) :: E) L a b ↔ UndirReach E L a b := by
    rw [undirReach_cons_iff]
    constructor
    · rintro (h' | ⟨hx, hy, _⟩)
      · exact h'
      · exact h.elim (fun hn => (hn hx).elim) fun hn => (hn hy).elim
    · exact Or.inl
  unfold cc comp
  congr 1; ext C; simp [hiff]

private theorem cc_cons_of_reach {E : List (α × α)} {L : Finset α} {x y : α}
    (hxy : UndirReach E L x y) : cc ((x, y) :: E) L = cc E L := by
  classical
  have hiff (a b : α) : UndirReach ((x, y) :: E) L a b ↔ UndirReach E L a b := by
    rw [undirReach_cons_iff]
    constructor
    · rintro (h' | ⟨_, _, ⟨hax, hyb⟩ | ⟨hay, hxb⟩⟩)
      · exact h'
      · exact (hax.trans hxy).trans hyb
      · exact (hay.trans (undirReach_symm hxy)).trans hxb
    · exact Or.inl
  unfold cc comp
  congr 1; ext C; simp [hiff]

private theorem cc_cons_of_not_reach {E : List (α × α)} {L : Finset α} {x y : α}
    (hx : x ∈ L) (hy : y ∈ L) (hnot : ¬ UndirReach E L x y) :
    2 ≤ cc E L ∧ cc ((x, y) :: E) L = cc E L - 1 := by
  classical
  set Cx := comp E L x
  set Cy := comp E L y
  set Cs := L.image (comp E L)
  have hCx_mem : Cx ∈ Cs := Finset.mem_image_of_mem _ hx
  have hCy_mem : Cy ∈ Cs := Finset.mem_image_of_mem _ hy
  have hCx_ne_Cy : Cx ≠ Cy := by
    intro heq
    have hyCx : y ∈ Cx := heq ▸ Finset.mem_filter.mpr ⟨hy, .refl⟩
    exact hnot (Finset.mem_filter.mp hyCx).2
  have htwo : 2 ≤ Cs.card := by
    have hsub : ({Cx, Cy} : Finset (Finset α)) ⊆ Cs := by
      intro C hC
      rcases Finset.mem_insert.mp hC with rfl | hC
      · exact hCx_mem
      · rw [Finset.mem_singleton.mp hC]; exact hCy_mem
    have h2 : ({Cx, Cy} : Finset (Finset α)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hCx_ne_Cy]), Finset.card_singleton]
    exact h2 ▸ Finset.card_le_card hsub
  have himg : L.image (comp ((x, y) :: E) L) =
      insert (Cx ∪ Cy) ((Cs.erase Cx).erase Cy) := by
    ext C
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨z, hz, rfl⟩
      by_cases hzx : UndirReach E L z x
      · left
        ext w
        simp only [comp, Finset.mem_filter, Finset.mem_union, Cx, Cy, undirReach_cons_iff]
        constructor
        · rintro ⟨hw, hzw | ⟨_, _, ⟨_, hyw⟩ | ⟨_, hxw⟩⟩⟩
          · exact Or.inl ⟨hw, (undirReach_symm hzx).trans hzw⟩
          · exact Or.inr ⟨hw, hyw⟩
          · exact Or.inl ⟨hw, hxw⟩
        · rintro (⟨hw, hxw⟩ | ⟨hw, hyw⟩)
          · exact ⟨hw, Or.inl (hzx.trans hxw)⟩
          · exact ⟨hw, Or.inr ⟨hx, hy, Or.inl ⟨hzx, hyw⟩⟩⟩
      · by_cases hzy : UndirReach E L z y
        · left
          ext w
          simp only [comp, Finset.mem_filter, Finset.mem_union, Cx, Cy, undirReach_cons_iff]
          constructor
          · rintro ⟨hw, hzw | ⟨_, _, ⟨_, hyw⟩ | ⟨_, hxw⟩⟩⟩
            · exact Or.inr ⟨hw, (undirReach_symm hzy).trans hzw⟩
            · exact Or.inr ⟨hw, hyw⟩
            · exact Or.inl ⟨hw, hxw⟩
          · rintro (⟨hw, hxw⟩ | ⟨hw, hyw⟩)
            · exact ⟨hw, Or.inr ⟨hx, hy, Or.inr ⟨hzy, hxw⟩⟩⟩
            · exact ⟨hw, Or.inl (hzy.trans hyw)⟩
        · right
          have hcz : comp ((x, y) :: E) L z = comp E L z := by
            ext w
            simp only [comp, Finset.mem_filter, undirReach_cons_iff]
            constructor
            · rintro ⟨hw, hzw | ⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩⟩
              · exact ⟨hw, hzw⟩
              · exact (hzx h1).elim
              · exact (hzy h1).elim
            · rintro ⟨hw, hzw⟩
              exact ⟨hw, Or.inl hzw⟩
          rw [hcz]
          refine ⟨fun heq => hzy ?_, fun heq => hzx ?_, Finset.mem_image_of_mem _ hz⟩
          · have : y ∈ comp E L z := heq.symm ▸ Finset.mem_filter.mpr ⟨hy, .refl⟩
            exact (Finset.mem_filter.mp this).2
          · have : x ∈ comp E L z := heq.symm ▸ Finset.mem_filter.mpr ⟨hx, .refl⟩
            exact (Finset.mem_filter.mp this).2
    · rintro (rfl | ⟨hCneCy, hCneCx, hCCs⟩)
      · refine ⟨x, hx, ?_⟩
        ext w
        simp only [comp, Finset.mem_filter, Finset.mem_union, Cx, Cy, undirReach_cons_iff]
        constructor
        · rintro ⟨hw, hxw | ⟨_, _, ⟨_, hyw⟩ | ⟨hxy, _⟩⟩⟩
          · exact Or.inl ⟨hw, hxw⟩
          · exact Or.inr ⟨hw, hyw⟩
          · exact (hnot hxy).elim
        · rintro (⟨hw, hxw⟩ | ⟨hw, hyw⟩)
          · exact ⟨hw, Or.inl hxw⟩
          · exact ⟨hw, Or.inr ⟨hx, hy, Or.inl ⟨.refl, hyw⟩⟩⟩
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hCCs
        have hzx : ¬ UndirReach E L z x := fun h => hCneCx (comp_eq_of_undirReach h)
        have hzy : ¬ UndirReach E L z y := fun h => hCneCy (comp_eq_of_undirReach h)
        refine ⟨z, hz, ?_⟩
        ext w
        simp only [comp, Finset.mem_filter, undirReach_cons_iff]
        constructor
        · rintro ⟨hw, hzw | ⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩⟩
          · exact ⟨hw, hzw⟩
          · exact (hzx h1).elim
          · exact (hzy h1).elim
        · rintro ⟨hw, hzw⟩
          exact ⟨hw, Or.inl hzw⟩
  have hnotmem : Cx ∪ Cy ∉ (Cs.erase Cx).erase Cy := by
    intro hmem
    obtain ⟨_, hneCx, hCs⟩ := by simpa only [Finset.mem_erase] using hmem
    obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp hCs
    have hxCz : x ∈ comp E L z := heq ▸ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, .refl⟩)
    have hzx : UndirReach E L z x := (Finset.mem_filter.mp hxCz).2
    have hCzCx : comp E L z = Cx := comp_eq_of_undirReach hzx
    exact hneCx (heq.symm.trans hCzCx)
  refine ⟨htwo, ?_⟩
  change (L.image (comp ((x, y) :: E) L)).card = Cs.card - 1
  rw [himg, Finset.card_insert_of_notMem hnotmem,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hCx_ne_Cy.symm, hCy_mem⟩),
    Finset.card_erase_of_mem hCx_mem]
  omega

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
  unfold phi
  have hfilt : (S.powersetCard (k + 1)).filter (Compat S k []) = S.powersetCard (k + 1) := by
    ext L
    simp [Compat, Acyclic]
  rw [hfilt]
  have hterm : ∀ L ∈ S.powersetCard (k + 1), 2 ^ (cc [] L - 1) = 2 ^ k := by
    intro L hL
    rw [cc_nil, (Finset.mem_powersetCard.mp hL).2]
    simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]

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
    exact ⟨haL, hreach.tail ⟨hcL, hb, Or.inl hcd⟩⟩

/-- Every term of `phi S k E` is covered by the sum of the two child potentials for any distinct
`a, b ∈ S`. -/
private theorem phi_le_add (S : Finset α) (k : ℕ) (E : List (α × α)) {a b : α}
    (hab : a ≠ b) :
    phi S k E ≤ phi S k ((a, b) :: E) + phi S k ((b, a) :: E) := by
  classical
  let W (E' : List (α × α)) (L : Finset α) : ℕ :=
    if Compat S k E' L then 2 ^ (cc E' L - 1) else 0
  have hrewrite (E' : List (α × α)) : phi S k E' = ∑ L ∈ S.powersetCard (k + 1), W E' L := by
    unfold phi
    rw [Finset.sum_filter]
  rw [hrewrite, hrewrite, hrewrite, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun L hL => ?_
  by_cases hcompat : Compat S k E L
  swap
  · simp [W, hcompat]
  have hW_E : W E L = 2 ^ (cc E L - 1) := by simp [W, hcompat]
  obtain ⟨hE, _, hdown⟩ := hcompat
  rw [hW_E]
  -- Helper: if `E' = (x, y) :: E` is acyclic and preserves downward closure of `L`, `W E' L` is
  -- `2 ^ (cc E' L - 1)`.
  have hcomp_cons (x y : α) (hnyx : ¬ Reaches E y x) (hxy_down : y ∈ L → x ∈ L) :
      Compat S k ((x, y) :: E) L := by
    refine ⟨acyclic_cons_iff.mpr ⟨hE, hnyx⟩, hL, fun u v huv hvL => ?_⟩
    rcases List.mem_cons.mp huv with heq | hmem
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact hxy_down hvL
    · exact hdown u v hmem hvL
  by_cases haL : a ∈ L <;> by_cases hbL : b ∈ L
  · -- Both `a, b ∈ L`: either already connected in `L`, or merging two components splits `2^(c-1)`.
    by_cases hreach : UndirReach E L a b
    · by_cases hba : Reaches E b a
      · have hnab : ¬ Reaches E a b := fun hab' => hab (acyclic_not_antisymm hE hab' hba)
        have hc2 := hcomp_cons b a hnab (fun _ => hbL)
        have hcc2 := cc_cons_of_reach (undirReach_symm hreach)
        have : W ((b, a) :: E) L = 2 ^ (cc E L - 1) := by simp [W, hc2, hcc2]
        omega
      · have hc1 := hcomp_cons a b hba (fun _ => haL)
        have hcc1 := cc_cons_of_reach hreach
        have : W ((a, b) :: E) L = 2 ^ (cc E L - 1) := by simp [W, hc1, hcc1]
        omega
    · have hnba : ¬ Reaches E b a := fun h =>
        hreach (undirReach_symm (undirReach_of_reaches_down hdown haL h).2)
      have hnab : ¬ Reaches E a b := fun h => hreach (undirReach_of_reaches_down hdown hbL h).2
      have hc1 := hcomp_cons a b hnba (fun _ => haL)
      have hc2 := hcomp_cons b a hnab (fun _ => hbL)
      obtain ⟨htwo, hcc1⟩ := cc_cons_of_not_reach haL hbL hreach
      obtain ⟨_, hcc2⟩ := cc_cons_of_not_reach hbL haL (fun h => hreach (undirReach_symm h))
      have hW1 : W ((a, b) :: E) L = 2 ^ (cc E L - 2) := by
        simp only [W, hc1, ↓reduceIte, hcc1, Nat.sub_sub]
      have hW2 : W ((b, a) :: E) L = 2 ^ (cc E L - 2) := by
        simp only [W, hc2, ↓reduceIte, hcc2, Nat.sub_sub]
      rw [hW1, hW2]
      have hexp : cc E L - 1 = (cc E L - 2) + 1 := by omega
      rw [hexp, pow_succ, Nat.mul_two]
  · -- `a ∈ L, b ∉ L`: `(a, b)` is forced and preserves `cc`.
    have hnba : ¬ Reaches E b a := fun h => hbL (undirReach_of_reaches_down hdown haL h).1
    have hc1 := hcomp_cons a b hnba (fun h => (hbL h).elim)
    have hcc1 := cc_cons_of_not_mem (E := E) (L := L) (x := a) (y := b) (Or.inr hbL)
    have : W ((a, b) :: E) L = 2 ^ (cc E L - 1) := by simp [W, hc1, hcc1]
    omega
  · -- `a ∉ L, b ∈ L`: `(b, a)` is forced and preserves `cc`.
    have hnab : ¬ Reaches E a b := fun h => haL (undirReach_of_reaches_down hdown hbL h).1
    have hc2 := hcomp_cons b a hnab (fun h => (haL h).elim)
    have hcc2 := cc_cons_of_not_mem (E := E) (L := L) (x := b) (y := a) (Or.inr haL)
    have : W ((b, a) :: E) L = 2 ^ (cc E L - 1) := by simp [W, hc2, hcc2]
    omega
  · -- Neither `a` nor `b` in `L`: at least one orientation is acyclic and preserves `cc`.
    by_cases hba : Reaches E b a
    · have hnab : ¬ Reaches E a b := fun hab' => hab (acyclic_not_antisymm hE hab' hba)
      have hc2 := hcomp_cons b a hnab (fun h => (haL h).elim)
      have hcc2 := cc_cons_of_not_mem (E := E) (L := L) (x := b) (y := a) (Or.inl hbL)
      have : W ((b, a) :: E) L = 2 ^ (cc E L - 1) := by simp [W, hc2, hcc2]
      omega
    · have hc1 := hcomp_cons a b hba (fun h => (hbL h).elim)
      have hcc1 := cc_cons_of_not_mem (E := E) (L := L) (x := a) (y := b) (Or.inl haL)
      have : W ((a, b) :: E) L = 2 ^ (cc E L - 1) := by simp [W, hc1, hcc1]
      omega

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
  -- Main induction along subprograms `q` of `p`: keep `phi S k E ≤ 2 ^ (q.countQueries oracle)`.
  suffices go : ∀ (q : FreeM (LEQuery α) (Option α)) (E T : List (α × α)),
      (∀ u v, (u, v) ∈ E → u ∈ S ∧ v ∈ S ∧ u ≠ v) →
      (∀ r, Extends S r₀ E r →
        (∀ c d, (c, d) ∈ T → c ∈ S → d ∈ S → c ≠ d → (c, d) ∈ E ∨ (d, c) ∈ E) ∧
        p.eval (LEQuery.oracleOf fun a b => decide (r a b)) =
          q.eval (LEQuery.oracleOf fun a b => decide (r a b)) ∧
        LEQuery.queriedPairs (LEQuery.oracleOf fun a b => decide (r a b)) p =
          T ++ LEQuery.queriedPairs (LEQuery.oracleOf fun a b => decide (r a b)) q) →
      0 < phi S k E →
      ∃ r, Extends S r₀ E r ∧
        phi S k E ≤ 2 ^ (q.countQueries (LEQuery.oracleOf fun a b => decide (r a b))) by
    have hphi_pos : 0 < phi S k [] := by
      rw [phi_nil, hScard]
      exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.two_pow_pos k)
    obtain ⟨r, hExt, hbound⟩ := go p [] [] (by simp)
      (fun r _ => ⟨by simp, rfl, by simp⟩) hphi_pos
    rw [phi_nil, hScard] at hbound
    let f a b := decide (r a b)
    have hf : (fun a b => f a b = true) = r := by funext a b; simp [f]
    refine ⟨f, hf.symm ▸ hExt.1, ?_⟩
    set d := p.countQueries (LEQuery.oracleOf f)
    have hkd : k ≤ d := by
      by_contra hlt
      have h1 : 2 ^ d < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
      have h2 : 1 ≤ xs.length.choose (k + 1) := Nat.choose_pos (by omega)
      have h3 : 2 ^ k ≤ xs.length.choose (k + 1) * 2 ^ k := Nat.le_mul_of_pos_left _ h2
      omega
    have hdiv : xs.length.choose (k + 1) ≤ 2 ^ (d - k) := by
      have hmul : xs.length.choose (k + 1) * 2 ^ k ≤ 2 ^ (d - k) * 2 ^ k := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hkd]
        exact hbound
      exact Nat.le_of_mul_le_mul_right hmul (Nat.two_pow_pos k)
    have hlog := Nat.clog_le_of_le_pow hdiv
    omega
  intro q
  induction q with
  | pure res =>
    intro E T hES hctx hpos
    -- Extract one compatible `L₀` from `0 < phi S k E` to witness an extending linear order `r₁`.
    have hne : ((S.powersetCard (k + 1)).filter (Compat S k E)).Nonempty := by
      by_contra hempty
      unfold phi at hpos
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at hpos
      simp at hpos
    obtain ⟨L₀, hL₀⟩ := hne
    obtain ⟨hE, hL₀P, hdown₀⟩ := (Finset.mem_filter.mp hL₀).2
    obtain ⟨r₁, hExt₁, -⟩ :=
      exists_extends_split (r₀ := r₀) hE hES (Finset.mem_powersetCard.mp hL₀P).1 hdown₀
    refine ⟨r₁, hExt₁, ?_⟩
    simp only [FreeM.countQueries_pure, pow_zero]
    -- Show that every compatible `L` equals `S.filter (Reaches E · m)` and has `cc E L = 1`.
    have := hExt₁.1
    obtain ⟨_, heval₁, _⟩ := hctx r₁ hExt₁
    obtain ⟨m, hm₁, _⟩ := hp r₁ (LEQuery.oracleOf fun a b => decide (r₁ a b)) (fun _ _ => rfl)
    have hres : res = some m := by
      rw [heval₁, FreeM.eval_pure] at hm₁
      exact hm₁
    have huniq : ∀ L ∈ (S.powersetCard (k + 1)).filter (Compat S k E),
        L = S.filter (Reaches E · m) ∧ cc E L = 1 := by
      intro L hL
      obtain ⟨hEL, hLP, hdown⟩ := (Finset.mem_filter.mp hL).2
      obtain ⟨hLS, hLcard⟩ := Finset.mem_powersetCard.mp hLP
      obtain ⟨r, hExt, hsplit⟩ := exists_extends_split (r₀ := r₀) hEL hES hLS hdown
      have := hExt.1
      obtain ⟨hTE, heval, hpairs⟩ := hctx r hExt
      let oracle : {ι : Type} → LEQuery α ι → ι := LEQuery.oracleOf fun a b => decide (r a b)
      obtain ⟨m', hm', hstat, hlo, -⟩ := hp.observedPaths hxs r oracle (fun _ _ => rfl)
      have hmm' : m' = m := by
        rw [heval, FreeM.eval_pure, hres, Option.some.injEq] at hm'
        exact hm'.symm
      rw [hmm'] at hstat hlo
      have hpairsT : LEQuery.queriedPairs oracle p = T := by
        simpa [oracle, LEQuery.queriedPairs_pure] using hpairs
      have hmS : m ∈ S := List.mem_toFinset.mpr hstat.mem
      -- Identify `L = {x ∈ S | r x m}` because `L < S \ L` and both have size `k + 1`.
      have hL_eq_le : L = S.filter (fun x => r x m) := by
        have hcard_le : (S.filter (fun x => r x m)).card = k + 1 := by
          have h1 := hstat.lt_countP_le
          have h2 := hstat.countP_lt_le
          rw [← hxs.card_eq_countP] at h1 h2
          change (S.filter fun z => ¬ r m z).card ≤ k at h2
          rw [filter_le_eq_insert_filter_lt r hmS,
            Finset.card_insert_of_notMem (by simp [refl_of r m])] at h1 ⊢
          omega
        have hmL : m ∈ L := by
          by_contra hmnotL
          have hsub : L ⊆ S.filter (fun x => ¬ r m x) := by
            intro x hxL
            refine Finset.mem_filter.mpr ⟨hLS hxL, fun hmx => ?_⟩
            have hxm := hsplit x hxL m (Finset.mem_sdiff.mpr ⟨hmS, hmnotL⟩)
            exact hmnotL (antisymm hmx hxm ▸ hxL)
          have hle_lt := hstat.countP_lt_le
          rw [← hxs.card_eq_countP] at hle_lt
          change (S.filter fun z => ¬ r m z).card ≤ k at hle_lt
          have := Finset.card_le_card hsub
          omega
        have hsub : S.filter (fun x => r x m) ⊆ L := by
          intro x hx
          obtain ⟨hxS, hxm⟩ := Finset.mem_filter.mp hx
          by_contra hxnotL
          have hmx := hsplit m hmL x (Finset.mem_sdiff.mpr ⟨hxS, hxnotL⟩)
          exact hxnotL (antisymm hxm hmx ▸ hmL)
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      -- Every `x ∈ L` has an observed path to `m` in `T`, hence a directed path in `E`.
      have hreach_m : ∀ x ∈ L, Reaches E x m := by
        intro x hxL
        have hxF : x ∈ S.filter (fun z => r z m) := hL_eq_le ▸ hxL
        have hxm : r x m := (Finset.mem_filter.mp hxF).2
        have hpath := hlo x (List.mem_toFinset.mp (hLS hxL)) hxm
        rw [hpairsT] at hpath
        have hstep_E : ∀ {u v}, SecondMin.ObservedBefore r T u v → r v m → (u, v) ∈ E := by
          intro u v hobs hvm
          obtain ⟨hne, huv, hT⟩ := hobs
          have hvS : v ∈ S := by
            by_contra hvnot
            exact hvnot (antisymm hvm (hExt.2.2.1 m hmS v hvnot) ▸ hmS)
          have huS : u ∈ S := by
            by_contra hunot
            exact hunot (antisymm (_root_.trans huv hvm) (hExt.2.2.1 m hmS u hunot) ▸ hmS)
          have hmem : (u, v) ∈ E ∨ (v, u) ∈ E := by
            rcases hT with hT | hT
            · exact hTE u v hT huS hvS hne
            · exact (hTE v u hT hvS huS hne.symm).symm
          rcases hmem with hmem | hmem
          · exact hmem
          · exact (hne (antisymm huv (hExt.2.1 v u hmem).2)).elim
        -- Convert the observed path `x →* m` to `Reaches E x m`.
        suffices ∀ z, Relation.ReflTransGen (SecondMin.ObservedBefore r T) z m → Reaches E z m by
          exact this x hpath
        intro z hz
        induction hz using Relation.ReflTransGen.head_induction_on with
        | refl => exact .refl
        | head huv hvm ih =>
          exact Relation.ReflTransGen.head (hstep_E huv (rel_of_reflTransGen_observedBefore hvm)) ih
      have hmL : m ∈ L :=
        hL_eq_le ▸ Finset.mem_filter.mpr ⟨hmS, refl_of r m⟩
      refine ⟨?_,
        cc_eq_one hmL fun x hxL => (undirReach_of_reaches_down hdown hmL (hreach_m x hxL)).2⟩
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun hxL => ⟨hLS hxL, hreach_m x hxL⟩,
        fun ⟨_, hxm⟩ => (undirReach_of_reaches_down hdown hmL hxm).1⟩
    unfold phi
    have hsub : (S.powersetCard (k + 1)).filter (Compat S k E) ⊆ {S.filter (Reaches E · m)} := by
      intro L hL
      exact Finset.mem_singleton.mpr (huniq L hL).1
    calc ∑ L ∈ (S.powersetCard (k + 1)).filter (Compat S k E), 2 ^ (cc E L - 1)
        = ∑ L ∈ (S.powersetCard (k + 1)).filter (Compat S k E), 1 :=
          Finset.sum_congr rfl fun L hL => by rw [(huniq L hL).2]; simp
      _ = ((S.powersetCard (k + 1)).filter (Compat S k E)).card := by simp
      _ ≤ ({S.filter (Reaches E · m)} : Finset (Finset α)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _
  | lift_bind op cont ih =>
    cases op with
    | le a b =>
      intro E T hES hctx hpos
      by_cases hinside : a ∈ S ∧ b ∈ S ∧ a ≠ b
      · obtain ⟨haS, hbS, hab⟩ := hinside
        have hsplit := phi_le_add S k E hab
        have descend (x y : α) (ans : Bool) (hxS : x ∈ S) (hyS : y ∈ S) (hxy : x ≠ y)
            (hpair : (a, b) = (x, y) ∨ (b, a) = (x, y))
            (hpos_xy : 0 < phi S k ((x, y) :: E))
            (hphi_le : phi S k E ≤ 2 * phi S k ((x, y) :: E))
            (hans : ∀ r, Extends S r₀ ((x, y) :: E) r → decide (r a b) = ans) :
            ∃ r, Extends S r₀ E r ∧
              phi S k E ≤ 2 ^ ((FreeM.lift (LEQuery.le a b) >>= cont).countQueries
                (LEQuery.oracleOf fun u v => decide (r u v))) := by
          have hES' : ∀ u v, (u, v) ∈ (x, y) :: E → u ∈ S ∧ v ∈ S ∧ u ≠ v := by
            intro u v huv
            rcases List.mem_cons.mp huv with heq | hmem
            · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              exact ⟨hxS, hyS, hxy⟩
            · exact hES u v hmem
          have hctx' : ∀ r, Extends S r₀ ((x, y) :: E) r →
              (∀ c d, (c, d) ∈ T ++ [(a, b)] → c ∈ S → d ∈ S → c ≠ d →
                (c, d) ∈ (x, y) :: E ∨ (d, c) ∈ (x, y) :: E) ∧
              p.eval (LEQuery.oracleOf fun u v => decide (r u v)) =
                (cont ans).eval (LEQuery.oracleOf fun u v => decide (r u v)) ∧
              LEQuery.queriedPairs (LEQuery.oracleOf fun u v => decide (r u v)) p =
                (T ++ [(a, b)]) ++
                  LEQuery.queriedPairs (LEQuery.oracleOf fun u v => decide (r u v))
                    (cont ans) := by
            intro r hExt'
            have hExt : Extends S r₀ E r :=
              ⟨hExt'.1, fun u v huv => hExt'.2.1 u v (List.mem_cons_of_mem _ huv), hExt'.2.2⟩
            obtain ⟨hTE, heval, hpairs⟩ := hctx r hExt
            have hrab := hans r hExt'
            refine ⟨?_, ?_, ?_⟩
            · intro c d hcd hcS hdS hne
              rcases List.mem_append.mp hcd with hcd | hcd
              · exact (hTE c d hcd hcS hdS hne).imp
                  (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
              · rcases Prod.mk.inj (List.mem_singleton.mp hcd) with ⟨rfl, rfl⟩
                rcases hpair with h | h <;> simp [h]
            · rw [heval, FreeM.bind_eq_bind, FreeM.eval_liftBind, LEQuery.oracleOf_le, hrab]
            · rw [hpairs, FreeM.bind_eq_bind, LEQuery.queriedPairs_liftBind, LEQuery.oracleOf_le,
                hrab, List.append_assoc, List.singleton_append]
          obtain ⟨r, hExt', hbound⟩ := ih ans ((x, y) :: E) (T ++ [(a, b)]) hES' hctx' hpos_xy
          have hExt : Extends S r₀ E r :=
            ⟨hExt'.1, fun u v huv => hExt'.2.1 u v (List.mem_cons_of_mem _ huv), hExt'.2.2⟩
          refine ⟨r, hExt, ?_⟩
          rw [FreeM.countQueries_liftBind, LEQuery.oracleOf_le, hans r hExt',
            Nat.add_comm, pow_succ, Nat.mul_two]
          omega
        simp only [FreeM.bind_eq_bind]
        by_cases hbranch : phi S k ((b, a) :: E) ≤ phi S k ((a, b) :: E)
        · exact descend a b true haS hbS hab (Or.inl rfl) (by omega) (by omega) fun r hExt' =>
            decide_eq_true (hExt'.2.1 a b (List.mem_cons_self ..)).2
        · exact descend b a false hbS haS hab.symm (Or.inr rfl) (by omega) (by omega)
            fun r hExt' => by
              have := hExt'.1
              exact decide_eq_false fun h =>
                hab (antisymm h (hExt'.2.1 b a (List.mem_cons_self ..)).2)
      · -- Self-comparison or query touching `Sᶜ`: answer is identical for every `r` extending `E`.
        let ans : Bool :=
          if a = b then true
          else if a ∈ S ∧ b ∉ S then true
          else if a ∉ S ∧ b ∈ S then false
          else decide (r₀ a b)
        have hans : ∀ r, Extends S r₀ E r → decide (r a b) = ans := by
          intro r hExt
          have := hExt.1
          by_cases heq : a = b
          · subst heq; simp [ans, refl_of r a]
          · by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
            · exact (hinside ⟨haS, hbS, heq⟩).elim
            · simp [ans, heq, haS, hbS, hExt.2.2.1 a haS b hbS]
            · have hba : r b a := hExt.2.2.1 b hbS a haS
              have hnab : ¬ r a b := fun h => heq (antisymm h hba)
              simp [ans, heq, haS, hbS, hnab]
            · simp [ans, heq, haS, hbS, hExt.2.2.2 a haS b hbS]
        have hctx' : ∀ r, Extends S r₀ E r →
            (∀ c d, (c, d) ∈ T ++ [(a, b)] → c ∈ S → d ∈ S → c ≠ d → (c, d) ∈ E ∨ (d, c) ∈ E) ∧
            p.eval (LEQuery.oracleOf fun x y => decide (r x y)) =
              (cont ans).eval (LEQuery.oracleOf fun x y => decide (r x y)) ∧
            LEQuery.queriedPairs (LEQuery.oracleOf fun x y => decide (r x y)) p =
              (T ++ [(a, b)]) ++
                LEQuery.queriedPairs (LEQuery.oracleOf fun x y => decide (r x y)) (cont ans) := by
          intro r hExt
          obtain ⟨hTE, heval, hpairs⟩ := hctx r hExt
          refine ⟨?_, ?_, ?_⟩
          · intro c d hcd hcS hdS hne
            rcases List.mem_append.mp hcd with hcd | hcd
            · exact hTE c d hcd hcS hdS hne
            · rcases Prod.mk.inj (List.mem_singleton.mp hcd) with ⟨rfl, rfl⟩
              exact (hinside ⟨hcS, hdS, hne⟩).elim
          · rw [heval, FreeM.bind_eq_bind, FreeM.eval_liftBind, LEQuery.oracleOf_le, hans r hExt]
          · rw [hpairs, FreeM.bind_eq_bind, LEQuery.queriedPairs_liftBind, LEQuery.oracleOf_le,
              hans r hExt, List.append_assoc, List.singleton_append]
        obtain ⟨r, hExt, hbound⟩ := ih ans E (T ++ [(a, b)]) hES hctx' hpos
        refine ⟨r, hExt, ?_⟩
        rw [FreeM.bind_eq_bind, FreeM.countQueries_liftBind, LEQuery.oracleOf_le, hans r hExt,
          Nat.add_comm, pow_succ, Nat.mul_two]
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
  · have hflip := hp.flip hxs
    obtain ⟨f, hf, hbound⟩ := fusseneggerGabow_left hflip hxs (by omega)
    let g : α → α → Bool := fun a b => f b a
    have hg : IsLinearOrder α (fun a b => g a b = true) :=
      inferInstanceAs (IsLinearOrder α (Function.swap fun a b => f a b = true))
    have hcount : (flipQueries p).countQueries (LEQuery.oracleOf f) =
        p.countQueries (LEQuery.oracleOf g) := by
      rw [countQueries_flipQueries]
      congr 1
    have hchoose : xs.length.choose (xs.length - 1 - k + 1) = xs.length.choose k := by
      have heq : xs.length - 1 - k + 1 = xs.length - k := by omega
      rw [heq, Nat.choose_symm (by omega)]
    rw [hcount, hchoose] at hbound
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
      else 0) := by
  apply LowerBound.of_nodup
  intro xs hxs
  by_cases hk : rank xs.length < xs.length
  · obtain ⟨f, -, h⟩ := halg.exists_fusseneggerGabow_le_countQueries hxs hk
    exact ⟨LEQuery.oracleOf f, by simpa [hk] using h⟩
  · exact ⟨LEQuery.oracleOf fun _ _ => true, by simp [hk]⟩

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
