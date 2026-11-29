/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Query.Select.SecondMin.Certificate
public import Mathlib.Logic.Relation
import CslibFrontier.Algorithms.Lean.Query.FreeM.LiftM
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Comparison certificates and order duality for general-rank selection

This module defines the comparison-query correctness specifications for selecting an element of
general zero-based rank `k` (`Cslib.Query.SelectsRankOn` for a single input list and
`Cslib.Query.IsRankSelectAlg` for an algorithm parameterized by a rank function `rank : ℕ → ℕ`),
together with two structural tools used by general-rank comparison lower bounds:

* **Order duality** (`Cslib.Query.flipQueries`, `Cslib.Query.SelectsRankOn.flip`): reversing the
  operands of every comparison query transforms a rank-`k` selector on `n` distinct keys into a
  rank-`(n - 1 - k)` selector with the same comparison count on the reversed linear order.
* **Crucial-path certificate** (`Cslib.Query.SelectsRankOn.observedPaths`): at termination on a
  list of `n` distinct keys against a linear order `r` with output `m` of rank `k`, every input key
  below `m` has a directed path of observed comparisons up to `m`, and every input key above `m`
  has a directed path of observed comparisons down to `m`. Every comparison strictly crossing `m`
  is disjoint from the `n - 1` crucial comparisons needed to witness these paths
  (`Cslib.Query.SelectsRankOn.length_sub_one_add_crossing_le_countQueries`), yielding in particular
  a universal `n - 1` comparison lower bound against every linear order
  (`Cslib.Query.SelectsRankOn.length_sub_one_le_countQueries`).

Programs may issue arbitrary `LEQuery` comparisons, including self-comparisons and queries
involving keys outside the input list.

## Main definitions

* `Cslib.Query.SelectsRankOn`: a comparison program selects rank `k` of a fixed input list against
  every linear order.
* `Cslib.Query.IsRankSelectAlg`: a comparison algorithm selects rank `rank xs.length` on every list
  of distinct keys with `rank xs.length < xs.length`.
* `Cslib.Query.flipQueries`: swap the operands of every comparison query in a program.

## Main results

* `Cslib.Query.SelectsRankOn.flip`: order duality sending rank `k` to rank `xs.length - 1 - k`.
* `Cslib.Query.SelectsRankOn.observedPaths`: observed comparison paths to and from the output `m`.
* `Cslib.Query.SelectsRankOn.length_sub_one_add_crossing_le_countQueries`: every run makes at least
  `n - 1` crucial comparisons plus all comparisons strictly crossing the output.
* `Cslib.Query.SelectsRankOn.length_sub_one_le_countQueries`,
  `Cslib.Query.IsRankSelectAlg.length_sub_one_le_countQueries`: `n - 1` comparisons against every
  linear order.
-/

public section

namespace Cslib.Query

variable {α : Type}

/-! ## Specifications -/

/-- `SelectsRankOn xs k p` asserts that against every oracle implementing a linear order `r`, the
comparison program `p` returns an element of zero-based rank `k` in `xs`. The program may issue
arbitrary `LEQuery` comparisons, including queries about keys outside `xs`. -/
@[expose] def SelectsRankOn (xs : List α) (k : ℕ) (p : FreeM (LEQuery α) (Option α)) : Prop :=
  ∀ (r : α → α → Prop) [DecidableRel r] [IsLinearOrder α r]
    (oracle : {ι : Type} → LEQuery α ι → ι),
    (∀ a b, oracle (.le a b) = decide (r a b)) →
    ∃ y, p.eval oracle = some y ∧ xs.IsOrderStatistic r k y

/-- `IsRankSelectAlg rank alg` asserts that against every oracle implementing a linear order,
`alg xs` selects the element of zero-based rank `rank xs.length` on every list `xs` of distinct
keys with `rank xs.length < xs.length`. Fixed-rank selection uses `rank := fun _ => k`; lower and
upper median selection use `fun n => (n - 1) / 2` and `fun n => n / 2`. -/
structure IsRankSelectAlg (rank : ℕ → ℕ)
    (alg : List α → FreeM (LEQuery α) (Option α)) : Prop where
  /-- On every duplicate-free list with in-range rank, `alg xs` selects rank `rank xs.length`. -/
  correct : ∀ xs : List α, xs.Nodup → rank xs.length < xs.length →
    SelectsRankOn xs (rank xs.length) (alg xs)

/-! ## Order-statistic cardinality facts -/

private theorem filter_eq_insert_filter_ne [DecidableEq α] {xs : List α} {m : α}
    (hm : m ∈ xs) (P : α → Prop) [DecidablePred P] (hPm : P m) :
    xs.toFinset.filter P = insert m (xs.toFinset.filter fun x => x ≠ m ∧ P x) := by
  ext x
  simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert]
  constructor
  · rintro ⟨hx, hPx⟩
    exact (eq_or_ne x m).imp_right fun hne => ⟨hx, hne, hPx⟩
  · rintro (hxm | ⟨hx, -, hPx⟩)
    · exact ⟨hxm ▸ hm, hxm ▸ hPm⟩
    · exact ⟨hx, hPx⟩

private theorem card_lt_and_gt_of_isOrderStatistic {r : α → α → Prop} [DecidableRel r]
    [IsLinearOrder α r] [DecidableEq α] {xs : List α} (hxs : xs.Nodup) {k : ℕ} {m : α}
    (hstat : xs.IsOrderStatistic r k m) :
    (xs.toFinset.filter fun x => x ≠ m ∧ r x m).card = k ∧
    (xs.toFinset.filter fun x => x ≠ m ∧ r m x).card = xs.length - 1 - k := by
  have hlt_iff (x : α) : ¬ r m x ↔ x ≠ m ∧ r x m := by
    refine ⟨fun h => ⟨fun hxm => h (hxm ▸ refl_of r m), (total_of r m x).resolve_left h⟩,
      fun ⟨hxm, hrxm⟩ hrmx => hxm (antisymm hrxm hrmx)⟩
  have hgt_iff (x : α) : ¬ r x m ↔ x ≠ m ∧ r m x := by
    refine ⟨fun h => ⟨fun hxm => h (hxm ▸ refl_of r m), (total_of r x m).resolve_left h⟩,
      fun ⟨hxm, hrmx⟩ hrxm => hxm (antisymm hrxm hrmx)⟩
  have hlt_le : (xs.toFinset.filter fun x => x ≠ m ∧ r x m).card ≤ k := by
    have h := hstat.countP_lt_le
    rw [← hxs.card_eq_countP] at h
    simpa only [hlt_iff] using h
  have hle_filter := filter_eq_insert_filter_ne hstat.mem (fun x => r x m) (refl_of r m)
  have hm_not : m ∉ xs.toFinset.filter fun x => x ≠ m ∧ r x m := by simp
  have hlt_card : (xs.toFinset.filter fun x => x ≠ m ∧ r x m).card = k := by
    have h := hstat.lt_countP_le
    rw [← hxs.card_eq_countP, hle_filter, Finset.card_insert_of_notMem hm_not] at h
    omega
  refine ⟨hlt_card, ?_⟩
  have hpart := xs.length_eq_countP_add_countP (fun x => decide (r x m))
  have hpart1 : xs.countP (fun x => decide (r x m)) =
      (xs.toFinset.filter fun x => r x m).card :=
    (hxs.card_eq_countP (P := fun x => r x m)).symm
  have hpart2 : xs.countP (fun a => decide ¬decide (r a m) = true) =
      (xs.toFinset.filter fun x => x ≠ m ∧ r m x).card := by
    rw [hxs.card_eq_countP]
    refine List.countP_congr fun x _ => ?_
    simp only [decide_eq_true_eq]
    exact hgt_iff x
  rw [hpart1, hpart2, hle_filter, Finset.card_insert_of_notMem hm_not, hlt_card] at hpart
  omega

/-- Reversing a linear order on a duplicate-free list complements zero-based order-statistic rank
from `k` to `xs.length - 1 - k`. -/
private theorem isOrderStatistic_swap {r : α → α → Prop} [DecidableRel r] [IsLinearOrder α r]
    {xs : List α} (hxs : xs.Nodup) {k : ℕ} {m : α} (hstat : xs.IsOrderStatistic r k m) :
    xs.IsOrderStatistic (Function.swap r) (xs.length - 1 - k) m := by
  classical
  obtain ⟨-, hgt⟩ := card_lt_and_gt_of_isOrderStatistic hxs hstat
  have hgt_iff (x : α) : ¬ r x m ↔ x ≠ m ∧ r m x :=
    ⟨fun h => ⟨fun hxm => h (hxm ▸ refl_of r m), (total_of r x m).resolve_left h⟩,
      fun ⟨hxm, hrmx⟩ hrxm => hxm (antisymm hrxm hrmx)⟩
  have hge_filter := filter_eq_insert_filter_ne hstat.mem (fun x => r m x) (refl_of r m)
  have hm_not : m ∉ xs.toFinset.filter fun x => x ≠ m ∧ r m x := by simp
  refine ⟨hstat.mem, ?_, ?_⟩
  · change xs.countP (fun x => decide (¬ r x m)) ≤ xs.length - 1 - k
    rw [← hxs.card_eq_countP]
    have heq : (xs.toFinset.filter fun x => ¬ r x m) =
        xs.toFinset.filter fun x => x ≠ m ∧ r m x := by
      ext x; simp [hgt_iff]
    rw [heq, hgt]
  · change xs.length - 1 - k < xs.countP (fun x => decide (r m x))
    rw [← hxs.card_eq_countP, hge_filter, Finset.card_insert_of_notMem hm_not, hgt]
    omega

/-! ## Order duality on comparison programs -/

/-- Query handler swapping the operands of every comparison query. -/
private def flipHandler : {ι : Type} → LEQuery α ι → FreeM (LEQuery α) ι
  | _, .le a b => LEQuery.ask b a

/-- Swap the operands of every comparison query in `p`. -/
def flipQueries {γ : Type} (p : FreeM (LEQuery α) γ) : FreeM (LEQuery α) γ :=
  p.liftM flipHandler

/-- The oracle obtained by swapping the arguments of every comparison query. -/
private def flipOracle (oracle : {ι : Type} → LEQuery α ι → ι) : {ι : Type} → LEQuery α ι → ι
  | _, .le a b => oracle (.le b a)

theorem eval_flipQueries {γ : Type} (oracle : {ι : Type} → LEQuery α ι → ι)
    (p : FreeM (LEQuery α) γ) :
    (flipQueries p).eval oracle = p.eval (fun {_} => fun | .le a b => oracle (.le b a)) := by
  rw [flipQueries, FreeM.eval_liftM]
  congr 1; funext ι q; cases q; rfl

theorem countQueries_flipQueries {γ : Type} (oracle : {ι : Type} → LEQuery α ι → ι)
    (p : FreeM (LEQuery α) γ) :
    (flipQueries p).countQueries oracle =
      p.countQueries (fun {_} => fun | .le a b => oracle (.le b a)) := by
  rw [flipQueries]
  change (p.liftM flipHandler).cost oracle (fun _ => 1) =
    p.cost (flipOracle oracle) (fun _ => 1)
  rw [FreeM.cost_liftM]
  congr 1
  · funext ι q; cases q; rfl
  · funext ι q; cases q; rfl

private theorem queriedPairs_flipQueries {γ : Type} (oracle : {ι : Type} → LEQuery α ι → ι)
    (p : FreeM (LEQuery α) γ) :
    LEQuery.queriedPairs oracle (flipQueries p) =
      (LEQuery.queriedPairs (flipOracle oracle) p).map Prod.swap := by
  induction p with
  | pure x =>
    simp [flipQueries, FreeM.liftM_pure]
  | lift_bind op cont ih =>
    cases op with
    | le a b =>
      rw [FreeM.bind_eq_bind, flipQueries, FreeM.liftM_lift_bind]
      simp only [flipHandler, LEQuery.ask, LEQuery.queriedPairs_liftBind, flipOracle, List.map_cons,
        Prod.swap_prod_mk]
      exact congrArg ((b, a) :: ·) (ih (oracle (.le b a)))

/-- **Order duality for rank selection.** Swapping the operands of every comparison turns a
rank-`k` selector on `n` distinct keys into a rank-`(n - 1 - k)` selector. -/
theorem SelectsRankOn.flip {xs : List α} {k : ℕ} {p : FreeM (LEQuery α) (Option α)}
    (hp : SelectsRankOn xs k p) (hxs : xs.Nodup) :
    SelectsRankOn xs (xs.length - 1 - k) (flipQueries p) := by
  intro r _ _ oracle horacle
  obtain ⟨y, hy, hstat⟩ := hp (Function.swap r) (flipOracle oracle) (fun a b => horacle b a)
  refine ⟨y, ?_, ?_⟩
  · rw [eval_flipQueries]; exact hy
  · simpa [Function.swap] using isOrderStatistic_swap (r := Function.swap r) hxs hstat

/-! ## Crucial-path certificate -/

/-- Reorder `r` by placing all elements satisfying `P` strictly below all elements not satisfying
`P`, keeping `r` within each half. -/
private def lowerFirst (r : α → α → Prop) (P : α → Prop) (a b : α) : Prop :=
  (P a ∧ ¬ P b) ∨ ((P a ↔ P b) ∧ r a b)

private theorem isLinearOrder_lowerFirst (r : α → α → Prop) [IsLinearOrder α r] (P : α → Prop) :
    IsLinearOrder α (lowerFirst r P) where
  refl a := Or.inr ⟨Iff.rfl, refl_of r a⟩
  trans a b c hab hbc := by
    unfold lowerFirst at hab hbc ⊢
    rcases hab with ⟨ha, hnb⟩ | ⟨hab, hrab⟩ <;> rcases hbc with ⟨hb, hnc⟩ | ⟨hbc, hrbc⟩
    · exact absurd hb hnb
    · exact Or.inl ⟨ha, mt hbc.mpr hnb⟩
    · exact Or.inl ⟨hab.mpr hb, hnc⟩
    · exact Or.inr ⟨hab.trans hbc, _root_.trans hrab hrbc⟩
  antisymm a b hab hba := by
    unfold lowerFirst at hab hba
    rcases hab with ⟨ha, hnb⟩ | ⟨hab, hrab⟩ <;> rcases hba with ⟨hb, hna⟩ | ⟨hba, hrba⟩
    · exact absurd ha hna
    · exact absurd (hba.mpr ha) hnb
    · exact absurd (hab.mpr hb) hna
    · exact antisymm hrab hrba
  total a b := by
    unfold lowerFirst
    by_cases ha : P a <;> by_cases hb : P b
    · exact (total_of r a b).imp (fun h => Or.inr ⟨by simp [ha, hb], h⟩)
        fun h => Or.inr ⟨by simp [ha, hb], h⟩
    · exact Or.inl (Or.inl ⟨ha, hb⟩)
    · exact Or.inr (Or.inl ⟨hb, ha⟩)
    · exact (total_of r a b).imp (fun h => Or.inr ⟨by simp [ha, hb], h⟩)
        fun h => Or.inr ⟨by simp [ha, hb], h⟩

private theorem agreeOn_lowerFirst {r : α → α → Prop} [IsLinearOrder α r] {T : List (α × α)}
    {P : α → Prop} (hdown : ∀ u v, SecondMin.ObservedBefore r T u v → P v → P u) :
    ∀ a b, (a, b) ∈ T → (r a b ↔ lowerFirst r P a b) := by
  have := isLinearOrder_lowerFirst r P
  have keep {u v : α} (h : SecondMin.ObservedBefore r T u v) : lowerFirst r P u v := by
    by_cases hu : P u
    · by_cases hv : P v
      · exact Or.inr ⟨by simp [hu, hv], h.2.1⟩
      · exact Or.inl ⟨hu, hv⟩
    · have hnv : ¬ P v := fun hv => hu (hdown u v h hv)
      exact Or.inr ⟨by simp [hu, hnv], h.2.1⟩
  intro a b hab
  rcases eq_or_ne a b with rfl | hne
  · exact ⟨fun _ => refl_of _ a, fun _ => refl_of _ a⟩
  · refine ⟨fun h => keep ⟨hne, h, Or.inl hab⟩, fun h => ?_⟩
    by_contra hnr
    have hba := keep ⟨hne.symm, (total_of r a b).resolve_left hnr, Or.inr hab⟩
    exact hne (antisymm h hba)

/-- Any directed path along `SecondMin.ObservedBefore r T` respects the underlying linear order
`r`. -/
theorem rel_of_reflTransGen_observedBefore {r : α → α → Prop} [IsLinearOrder α r]
    {T : List (α × α)} {x y : α}
    (h : Relation.ReflTransGen (SecondMin.ObservedBefore r T) x y) : r x y := by
  induction h with
  | refl => exact refl_of r x
  | tail _ hstep ih => exact _root_.trans ih hstep.2.1

/-- Every element of `xs` below the output `m` has an observed path to `m`. -/
private theorem observedPath_to_output {xs : List α} {k : ℕ} {p : FreeM (LEQuery α) (Option α)}
    (hp : SelectsRankOn xs k p) (hxs : xs.Nodup) (r : α → α → Prop) [DecidableRel r]
    [IsLinearOrder α r] (oracle : {ι : Type} → LEQuery α ι → ι)
    (horacle : ∀ a b, oracle (.le a b) = decide (r a b)) {m : α}
    (hm : p.eval oracle = some m) (hstat : xs.IsOrderStatistic r k m) :
    ∀ x ∈ xs, r x m →
      Relation.ReflTransGen (SecondMin.ObservedBefore r (LEQuery.queriedPairs oracle p)) x m := by
  classical
  let T := LEQuery.queriedPairs oracle p
  let P : α → Prop := fun x => Relation.ReflTransGen (SecondMin.ObservedBefore r T) x m
  have hdown : ∀ u v, SecondMin.ObservedBefore r T u v → P v → P u :=
    fun _ _ huv hv => Relation.ReflTransGen.head huv hv
  let r' := lowerFirst r P
  have : IsLinearOrder α r' := isLinearOrder_lowerFirst r P
  let alt : {ι : Type} → LEQuery α ι → ι := LEQuery.oracleOf fun a b => decide (r' a b)
  have hagree := agreeOn_lowerFirst hdown
  obtain ⟨m', hm', hstat'⟩ := hp r' alt (fun _ _ => rfl)
  have heval : p.eval oracle = p.eval alt :=
    (LEQuery.eval_eq_of_agree oracle alt p fun a b hab => by
      simp only [horacle, alt, LEQuery.oracleOf_le]
      exact decide_eq_decide.mpr (hagree a b hab)).symm
  have hmm' : m = m' := Option.some.inj (hm.symm.trans (heval.trans hm'))
  subst hmm'
  have hr'_iff (x : α) : r' x m ↔ P x := by
    have hPm : P m := Relation.ReflTransGen.refl
    constructor
    · rintro (⟨hPx, _⟩ | ⟨hiff, _⟩)
      · exact hPx
      · exact hiff.mpr hPm
    · intro hPx
      exact Or.inr ⟨by simp [hPx, hPm], rel_of_reflTransGen_observedBefore hPx⟩
  have hsub : xs.toFinset.filter P ⊆ xs.toFinset.filter (fun x => r x m) := by
    intro x hx
    simp only [Finset.mem_filter, List.mem_toFinset] at hx ⊢
    exact ⟨hx.1, rel_of_reflTransGen_observedBefore hx.2⟩
  have hcard_le : (xs.toFinset.filter (fun x => r x m)).card ≤ (xs.toFinset.filter P).card := by
    have h1 := (card_lt_and_gt_of_isOrderStatistic hxs hstat).1
    have h2 := hstat'.lt_countP_le
    rw [← hxs.card_eq_countP] at h2
    have heqP : (xs.toFinset.filter fun x => r' x m) = xs.toFinset.filter P := by
      ext x; simp [hr'_iff]
    rw [heqP] at h2
    have hle_filter := filter_eq_insert_filter_ne hstat.mem (fun x => r x m) (refl_of r m)
    have hm_not : m ∉ xs.toFinset.filter fun x => x ≠ m ∧ r x m := by simp
    rw [hle_filter, Finset.card_insert_of_notMem hm_not, h1]
    omega
  have heq : xs.toFinset.filter P = xs.toFinset.filter (fun x => r x m) :=
    Finset.eq_of_subset_of_card_le hsub hcard_le
  intro x hx hxm
  have : x ∈ xs.toFinset.filter P := heq ▸ Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx, hxm⟩
  exact (Finset.mem_filter.mp this).2

/-- **Crucial-path certificate for rank selection.** Against every linear order `r`, a correct
rank-`k` comparison program on a list of distinct keys returns an element `m` of rank `k` such
that every key of `xs` below `m` has an observed path up to `m` and every key above `m` has an
observed path down from `m`. -/
theorem SelectsRankOn.observedPaths {xs : List α} {k : ℕ} {p : FreeM (LEQuery α) (Option α)}
    (hp : SelectsRankOn xs k p) (hxs : xs.Nodup) (r : α → α → Prop) [DecidableRel r]
    [IsLinearOrder α r] (oracle : {ι : Type} → LEQuery α ι → ι)
    (horacle : ∀ a b, oracle (.le a b) = decide (r a b)) :
    let T := LEQuery.queriedPairs oracle p
    ∃ m, p.eval oracle = some m ∧ xs.IsOrderStatistic r k m ∧
      (∀ x ∈ xs, r x m → Relation.ReflTransGen (SecondMin.ObservedBefore r T) x m) ∧
      (∀ y ∈ xs, r m y → Relation.ReflTransGen (SecondMin.ObservedBefore r T) m y) := by
  obtain ⟨m, hm, hstat⟩ := hp r oracle horacle
  refine ⟨m, hm, hstat, observedPath_to_output hp hxs r oracle horacle hm hstat, ?_⟩
  have hflip := hp.flip hxs
  have hm' : (flipQueries p).eval (flipOracle oracle) = some m := by
    rw [eval_flipQueries]
    convert hm using 2
    funext ι q; cases q; rfl
  have hstat' : xs.IsOrderStatistic (Function.swap r) (xs.length - 1 - k) m :=
    isOrderStatistic_swap hxs hstat
  have hfrom := observedPath_to_output hflip hxs (Function.swap r) (flipOracle oracle)
    (fun a b => horacle b a) hm' hstat'
  have hTswap : LEQuery.queriedPairs (flipOracle oracle) (flipQueries p) =
      (LEQuery.queriedPairs oracle p).map Prod.swap := by
    rw [queriedPairs_flipQueries]
    congr 1
    have hinv : (fun {ι : Type} (q : LEQuery α ι) => flipOracle (flipOracle oracle) q) =
        fun {ι : Type} (q : LEQuery α ι) => oracle q := by
      funext ι q; cases q; rfl
    exact congrArg (fun (o : {ι : Type} → LEQuery α ι → ι) => LEQuery.queriedPairs o p) hinv
  rw [hTswap] at hfrom
  intro y hy hmy
  have hpath := hfrom y hy hmy
  have hsub : ∀ u v,
      SecondMin.ObservedBefore (Function.swap r) ((LEQuery.queriedPairs oracle p).map Prod.swap)
        u v →
      Function.swap (SecondMin.ObservedBefore r (LEQuery.queriedPairs oracle p)) u v := by
    rintro u v ⟨hne, hvu, hmem | hmem⟩
    · simp only [List.mem_map, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq] at hmem
      obtain ⟨a, b, hab, rfl, rfl⟩ := hmem
      exact ⟨hne.symm, hvu, Or.inl hab⟩
    · simp only [List.mem_map, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq] at hmem
      obtain ⟨a, b, hab, rfl, rfl⟩ := hmem
      exact ⟨hne.symm, hvu, Or.inr hab⟩
  refine Relation.reflTransGen_swap.mp ?_
  clear hm hstat hm' hstat' hfrom hmy
  induction hpath with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (hsub _ _ hs)

private theorem length_filter_disjoint3 {β : Type*} (l : List β) (p₁ p₂ p₃ : β → Bool)
    (h12 : ∀ x, p₁ x = true → p₂ x = true → False)
    (h13 : ∀ x, p₁ x = true → p₃ x = true → False)
    (h23 : ∀ x, p₂ x = true → p₃ x = true → False) :
    (l.filter p₁).length + (l.filter p₂).length + (l.filter p₃).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons]
    cases h1 : p₁ x <;> cases h2 : p₂ x <;> cases h3 : p₃ x
    all_goals simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
    all_goals first | omega | exact (h12 x h1 h2).elim | exact (h13 x h1 h3).elim |
      exact (h23 x h2 h3).elim

/-- **Crucial-plus-crossing comparison count.** Against every linear order `r`, the comparisons of
a correct rank-`k` selector on `n` distinct keys partition into at least `n - 1` crucial
comparisons plus all comparisons strictly crossing the output `m`. -/
theorem SelectsRankOn.length_sub_one_add_crossing_le_countQueries [DecidableEq α]
    {xs : List α} {k : ℕ} {p : FreeM (LEQuery α) (Option α)} (hp : SelectsRankOn xs k p)
    (hxs : xs.Nodup) (r : α → α → Prop) [DecidableRel r] [IsLinearOrder α r]
    (oracle : {ι : Type} → LEQuery α ι → ι) (horacle : ∀ a b, oracle (.le a b) = decide (r a b)) :
    ∃ m, p.eval oracle = some m ∧ xs.IsOrderStatistic r k m ∧
      xs.length - 1 +
        ((LEQuery.queriedPairs oracle p).filter fun q =>
          decide ((q.1 ≠ m ∧ r q.1 m ∧ q.2 ≠ m ∧ r m q.2) ∨
            (q.2 ≠ m ∧ r q.2 m ∧ q.1 ≠ m ∧ r m q.1))).length ≤ p.countQueries oracle := by
  obtain ⟨m, hm, hstat, hlo, hhi⟩ := hp.observedPaths hxs r oracle horacle
  let T := LEQuery.queriedPairs oracle p
  let isLo : α × α → Bool := fun q =>
    decide (q.1 ≠ q.2 ∧ ((r q.1 q.2 ∧ r q.2 m) ∨ (¬ r q.1 q.2 ∧ r q.1 m)))
  let isHi : α × α → Bool := fun q =>
    decide (q.1 ≠ q.2 ∧ ((r q.1 q.2 ∧ r m q.1) ∨ (¬ r q.1 q.2 ∧ r m q.2)))
  let isCross : α × α → Bool := fun q =>
    decide ((q.1 ≠ m ∧ r q.1 m ∧ q.2 ≠ m ∧ r m q.2) ∨
      (q.2 ≠ m ∧ r q.2 m ∧ q.1 ≠ m ∧ r m q.1))
  have hdisj : (T.filter isLo).length + (T.filter isHi).length + (T.filter isCross).length ≤
      T.length := by
    apply length_filter_disjoint3
    · rintro ⟨a, b⟩ h1 h2
      simp only [isLo, isHi, decide_eq_true_eq] at h1 h2
      rcases h1.2 with ⟨hab, hbm⟩ | ⟨hnab, ham⟩ <;> rcases h2.2 with ⟨_, hma⟩ | ⟨hnab', hmb⟩
      · exact h1.1 (antisymm hab (_root_.trans hbm hma))
      · exact hnab' hab
      · exact hnab (by assumption)
      · exact hnab (_root_.trans ham hmb)
    · rintro ⟨a, b⟩ h1 h3
      simp only [isLo, isCross, decide_eq_true_eq] at h1 h3
      rcases h1.2 with ⟨hab, hbm⟩ | ⟨hnab, ham⟩ <;>
        rcases h3 with ⟨ham', hram, hbm', hrmb⟩ | ⟨hbm', hrbm, ham', hrma⟩
      · exact hbm' (antisymm hbm hrmb)
      · exact ham' (antisymm (_root_.trans hab hrbm) hrma)
      · exact hnab (_root_.trans hram (_root_.trans hrmb (refl_of r b)))
      · exact ham' (antisymm ham hrma)
    · rintro ⟨a, b⟩ h2 h3
      simp only [isHi, isCross, decide_eq_true_eq] at h2 h3
      rcases h2.2 with ⟨hab, hma⟩ | ⟨hnab, hmb⟩ <;>
        rcases h3 with ⟨ham', hram, hbm', hrmb⟩ | ⟨hbm', hrbm, ham', hrma⟩
      · exact ham' (antisymm hram hma)
      · exact hbm' (antisymm hrbm (_root_.trans hma hab))
      · exact hnab (_root_.trans hram hrmb)
      · exact hbm' (antisymm hrbm hmb)
  obtain ⟨hcard_lo, hcard_hi⟩ := card_lt_and_gt_of_isOrderStatistic hxs hstat
  let loKey : α × α → α := fun q => if r q.1 q.2 then q.1 else q.2
  have hsub_lo : xs.toFinset.filter (fun x => x ≠ m ∧ r x m) ⊆
      ((T.filter isLo).map loKey).toFinset := by
    intro x hx
    simp only [Finset.mem_filter, List.mem_toFinset] at hx
    obtain ⟨hxmem, hxm, hrxm⟩ := hx
    rcases Relation.ReflTransGen.cases_head (hlo x hxmem hrxm) with rfl | ⟨b, hab, hbm⟩
    · exact (hxm rfl).elim
    · have hrbm : r b m := rel_of_reflTransGen_observedBefore hbm
      obtain ⟨hneb, hrab, hT | hT⟩ := hab
      · refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨(x, b), List.mem_filter.mpr ⟨hT, ?_⟩, ?_⟩)
        · simp [isLo, hneb, hrab, hrbm]
        · simp [loKey, hrab]
      · have hnrb : ¬ r b x := fun h => hneb (antisymm hrab h)
        refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨(b, x), List.mem_filter.mpr ⟨hT, ?_⟩, ?_⟩)
        · simp [isLo, hneb.symm, hnrb, hrbm]
        · simp [loKey, hnrb]
  let hiKey : α × α → α := fun q => if r q.1 q.2 then q.2 else q.1
  have hsub_hi : xs.toFinset.filter (fun y => y ≠ m ∧ r m y) ⊆
      ((T.filter isHi).map hiKey).toFinset := by
    intro y hy
    simp only [Finset.mem_filter, List.mem_toFinset] at hy
    obtain ⟨hymem, hym, hrmy⟩ := hy
    rcases hhi y hymem hrmy with _ | ⟨hmb, hby⟩
    · exact (hym rfl).elim
    · rename_i b
      have hrmb : r m b := rel_of_reflTransGen_observedBefore hmb
      obtain ⟨hne, hrby, hT | hT⟩ := hby
      · refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨(b, y), List.mem_filter.mpr ⟨hT, ?_⟩, ?_⟩)
        · simp [isHi, hne, hrby, hrmb]
        · simp [hiKey, hrby]
      · have hnry : ¬ r y b := fun h => hne (antisymm hrby h)
        refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨(y, b), List.mem_filter.mpr ⟨hT, ?_⟩, ?_⟩)
        · simp [isHi, hne.symm, hnry, hrmb]
        · simp [hiKey, hnry]
  have hk_le : k ≤ (T.filter isLo).length := by
    calc k = (xs.toFinset.filter fun x => x ≠ m ∧ r x m).card := hcard_lo.symm
      _ ≤ ((T.filter isLo).map loKey).toFinset.card := Finset.card_le_card hsub_lo
      _ ≤ ((T.filter isLo).map loKey).length := List.toFinset_card_le _
      _ = (T.filter isLo).length := List.length_map _
  have hhi_le : xs.length - 1 - k ≤ (T.filter isHi).length := by
    calc xs.length - 1 - k = (xs.toFinset.filter fun y => y ≠ m ∧ r m y).card := hcard_hi.symm
      _ ≤ ((T.filter isHi).map hiKey).toFinset.card := Finset.card_le_card hsub_hi
      _ ≤ ((T.filter isHi).map hiKey).length := List.toFinset_card_le _
      _ = (T.filter isHi).length := List.length_map _
  have hk_lt := hstat.lt_length
  have hlenT : T.length = p.countQueries oracle := LEQuery.length_queriedPairs oracle p
  refine ⟨m, hm, hstat, ?_⟩
  change xs.length - 1 + (T.filter isCross).length ≤ p.countQueries oracle
  omega

/-- **Universal `n - 1` comparison lower bound for general rank.** Against every oracle
implementing a linear order, a correct rank-`k` selector makes at least `n - 1` comparisons on
every list of `n` distinct keys. -/
theorem SelectsRankOn.length_sub_one_le_countQueries {xs : List α} {k : ℕ}
    {p : FreeM (LEQuery α) (Option α)} (hp : SelectsRankOn xs k p) (hxs : xs.Nodup)
    (r : α → α → Prop) [DecidableRel r] [IsLinearOrder α r]
    (oracle : {ι : Type} → LEQuery α ι → ι) (horacle : ∀ a b, oracle (.le a b) = decide (r a b)) :
    xs.length - 1 ≤ p.countQueries oracle := by
  classical
  obtain ⟨_, _, _, h⟩ := hp.length_sub_one_add_crossing_le_countQueries hxs r oracle horacle
  exact (Nat.le_add_right _ _).trans h

/-- Against every oracle implementing a linear order, every correct rank-selection algorithm makes
at least `n - 1` comparisons on every list of `n` distinct keys with in-range rank. -/
theorem IsRankSelectAlg.length_sub_one_le_countQueries {rank : ℕ → ℕ}
    {alg : List α → FreeM (LEQuery α) (Option α)} (halg : IsRankSelectAlg rank alg)
    (r : α → α → Prop) [DecidableRel r] [IsLinearOrder α r]
    (oracle : {ι : Type} → LEQuery α ι → ι) (horacle : ∀ a b, oracle (.le a b) = decide (r a b))
    {xs : List α} (hxs : xs.Nodup) (hk : rank xs.length < xs.length) :
    xs.length - 1 ≤ (alg xs).countQueries oracle :=
  (halg.correct xs hxs hk).length_sub_one_le_countQueries hxs r oracle horacle

end Cslib.Query
