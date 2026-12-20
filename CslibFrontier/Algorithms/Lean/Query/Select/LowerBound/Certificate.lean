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
import CslibFrontier.Foundations.Data.List.Finset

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

private theorem not_rel_iff {r : α → α → Prop} [IsLinearOrder α r] {a b : α} :
    ¬ r a b ↔ b ≠ a ∧ r b a :=
  ⟨fun h => ⟨fun hba => h (hba ▸ refl_of r a), (total_of r a b).resolve_left h⟩,
    fun ⟨hba, hrba⟩ hrab => hba (antisymm hrba hrab)⟩

private theorem card_filter_eq_succ_ne [DecidableEq α] {xs : List α} {m : α}
    (hm : m ∈ xs) (P : α → Prop) [DecidablePred P] (hPm : P m) :
    (xs.toFinset.filter P).card = (xs.toFinset.filter fun x => x ≠ m ∧ P x).card + 1 := by
  have h : (xs.toFinset.filter P).erase m = xs.toFinset.filter fun x => x ≠ m ∧ P x := by
    ext x
    simp [and_left_comm]
  rw [← h, Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hm, hPm⟩)]

/-- The rank-`k` order statistic `m` of a duplicate-free list `xs` has exactly `k` keys of `xs`
strictly below it and `xs.length - 1 - k` strictly above it. -/
theorem card_lt_and_gt_of_isOrderStatistic {r : α → α → Prop} [DecidableRel r]
    [IsLinearOrder α r] [DecidableEq α] {xs : List α} (hxs : xs.Nodup) {k : ℕ} {m : α}
    (hstat : xs.IsOrderStatistic r k m) :
    (xs.toFinset.filter fun x => x ≠ m ∧ r x m).card = k ∧
    (xs.toFinset.filter fun x => x ≠ m ∧ r m x).card = xs.length - 1 - k := by
  have h1 := hstat.countP_lt_le
  have h2 := hstat.lt_countP_le
  rw [← hxs.card_eq_countP] at h1 h2
  simp only [not_rel_iff] at h1
  rw [card_filter_eq_succ_ne hstat.mem (fun x => r x m) (refl_of r m)] at h2
  have hpart := Finset.card_filter_add_card_filter_not (s := xs.toFinset) (p := fun x => r x m)
  rw [List.toFinset_card_of_nodup hxs,
    card_filter_eq_succ_ne hstat.mem (fun x => r x m) (refl_of r m)] at hpart
  simp only [not_rel_iff, ne_comm (a := m)] at hpart
  omega

/-- Reversing a linear order on a duplicate-free list complements zero-based order-statistic rank
from `k` to `xs.length - 1 - k`. -/
private theorem isOrderStatistic_swap {r : α → α → Prop} [DecidableRel r] [IsLinearOrder α r]
    {xs : List α} (hxs : xs.Nodup) {k : ℕ} {m : α} (hstat : xs.IsOrderStatistic r k m) :
    xs.IsOrderStatistic (Function.swap r) (xs.length - 1 - k) m := by
  classical
  obtain ⟨-, hgt⟩ := card_lt_and_gt_of_isOrderStatistic hxs hstat
  refine ⟨hstat.mem, ?_, ?_⟩
  · change xs.countP (fun x => decide (¬ r x m)) ≤ _
    rw [← hxs.card_eq_countP]
    simp only [not_rel_iff, ne_comm (a := m), hgt, le_refl]
  · change _ < xs.countP (fun x => decide (r m x))
    rw [← hxs.card_eq_countP, card_filter_eq_succ_ne hstat.mem (fun x => r m x) (refl_of r m), hgt]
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

private theorem leQuery_ext {β : Type → Type} {f g : {ι : Type} → LEQuery α ι → β ι}
    (h : ∀ a b, f (.le a b) = g (.le a b)) :
    (fun {ι} => f (ι := ι)) = (fun {ι} => g (ι := ι)) := by
  funext ι q
  cases q
  exact h _ _

theorem eval_flipQueries {γ : Type} (oracle : {ι : Type} → LEQuery α ι → ι)
    (p : FreeM (LEQuery α) γ) :
    (flipQueries p).eval oracle = p.eval (fun {_} => fun | .le a b => oracle (.le b a)) := by
  rw [flipQueries, FreeM.eval_liftM]
  congr 1
  exact leQuery_ext fun _ _ => rfl

theorem countQueries_flipQueries {γ : Type} (oracle : {ι : Type} → LEQuery α ι → ι)
    (p : FreeM (LEQuery α) γ) :
    (flipQueries p).countQueries oracle =
      p.countQueries (fun {_} => fun | .le a b => oracle (.le b a)) := by
  rw [flipQueries, FreeM.countQueries, FreeM.countQueries, FreeM.cost_liftM]
  congr 1 <;> exact leQuery_ext fun _ _ => rfl

private theorem queriedPairs_flipQueries {γ : Type} (oracle : {ι : Type} → LEQuery α ι → ι)
    (p : FreeM (LEQuery α) γ) :
    LEQuery.queriedPairs oracle (flipQueries p) =
      (LEQuery.queriedPairs (flipOracle oracle) p).map Prod.swap := by
  induction p with
  | pure _ => simp [flipQueries, FreeM.liftM_pure]
  | lift_bind op _ ih =>
    cases op with
    | le a b =>
      rw [FreeM.bind_eq_bind, flipQueries, FreeM.liftM_lift_bind]
      simp only [flipHandler, LEQuery.ask, LEQuery.queriedPairs_liftBind, flipOracle, List.map_cons,
        Prod.swap_prod_mk]
      exact congrArg _ (ih _)

/-- **Order duality for rank selection.** Swapping the operands of every comparison turns a
rank-`k` selector on `n` distinct keys into a rank-`(n - 1 - k)` selector. -/
theorem SelectsRankOn.flip {xs : List α} {k : ℕ} {p : FreeM (LEQuery α) (Option α)}
    (hp : SelectsRankOn xs k p) (hxs : xs.Nodup) :
    SelectsRankOn xs (xs.length - 1 - k) (flipQueries p) := by
  intro r _ _ oracle horacle
  obtain ⟨y, hy, hstat⟩ := hp (Function.swap r) (flipOracle oracle) (fun a b => horacle b a)
  exact ⟨y, (eval_flipQueries oracle p).trans hy,
    by simpa [Function.swap] using isOrderStatistic_swap (r := Function.swap r) hxs hstat⟩

/-! ## Crucial-path certificate -/

/-- Reorder `r` by placing all elements satisfying `P` strictly below all elements not satisfying
`P`, keeping `r` within each half. -/
private def lowerFirst (r : α → α → Prop) (P : α → Prop) (a b : α) : Prop :=
  (P a ∧ ¬ P b) ∨ ((P a ↔ P b) ∧ r a b)

private theorem isLinearOrder_lowerFirst (r : α → α → Prop) [IsLinearOrder α r] (P : α → Prop) :
    IsLinearOrder α (lowerFirst r P) where
  refl a := Or.inr ⟨Iff.rfl, refl_of r a⟩
  trans a b c hab hbc := by
    have := _root_.trans (r := r) (a := a) (b := b) (c := c)
    grind [lowerFirst]
  antisymm a b hab hba := by
    have := antisymm (r := r) (a := a) (b := b)
    grind [lowerFirst]
  total a b := by
    have := total_of r a b
    grind [lowerFirst]

private theorem agreeOn_lowerFirst {r : α → α → Prop} [IsLinearOrder α r] {T : List (α × α)}
    {P : α → Prop} (hdown : ∀ u v, SecondMin.ObservedBefore r T u v → P v → P u) :
    ∀ a b, (a, b) ∈ T → (r a b ↔ lowerFirst r P a b) := by
  intro a b hab
  have h1 := hdown a b
  have h2 := hdown b a
  have := antisymm (r := r) (a := a) (b := b)
  have := total_of r a b
  have := refl_of r a
  grind [lowerFirst, SecondMin.ObservedBefore]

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
  let r' := lowerFirst r P
  have : IsLinearOrder α r' := isLinearOrder_lowerFirst r P
  let alt : {ι : Type} → LEQuery α ι → ι := LEQuery.oracleOf fun a b => decide (r' a b)
  have hagree := agreeOn_lowerFirst (r := r) (T := T) (P := P) fun _ _ => .head
  obtain ⟨m', hm', hstat'⟩ := hp r' alt (fun _ _ => rfl)
  obtain rfl : m = m' := Option.some.inj <| hm.symm.trans <|
    (LEQuery.eval_eq_of_agree oracle alt p fun a b hab => by
      simp only [horacle, alt, LEQuery.oracleOf_le]
      exact decide_eq_decide.mpr (hagree a b hab)).symm.trans hm'
  have hr'_iff (x : α) : r' x m ↔ P x := by
    have hPm : P m := .refl
    have := @rel_of_reflTransGen_observedBefore _ r _ T x m
    grind [lowerFirst]
  have hsub : xs.toFinset.filter P ⊆ xs.toFinset.filter (fun x => r x m) := fun x hx => by
    simp only [Finset.mem_filter, List.mem_toFinset] at hx ⊢
    exact ⟨hx.1, rel_of_reflTransGen_observedBefore hx.2⟩
  have hcard_le : (xs.toFinset.filter (fun x => r x m)).card ≤ (xs.toFinset.filter P).card := by
    have h1 := (card_lt_and_gt_of_isOrderStatistic hxs hstat).1
    have h2 := hstat'.lt_countP_le
    rw [← hxs.card_eq_countP] at h2
    simp only [hr'_iff] at h2
    rw [card_filter_eq_succ_ne hstat.mem (fun x => r x m) (refl_of r m), h1]
    convert h2 using 0
    grind
  have heq := Finset.eq_of_subset_of_card_le hsub hcard_le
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
  have hinv := leQuery_ext (f := flipOracle (flipOracle oracle)) (g := oracle) fun _ _ => rfl
  have hm' : (flipQueries p).eval (flipOracle oracle) = some m := by
    rw [eval_flipQueries]
    exact (congrArg (p.eval ·) hinv).trans hm
  have hfrom := observedPath_to_output (hp.flip hxs) hxs (Function.swap r) (flipOracle oracle)
    (fun a b => horacle b a) hm' (isOrderStatistic_swap hxs hstat)
  rw [queriedPairs_flipQueries, hinv] at hfrom
  refine fun y hy hmy => Relation.reflTransGen_swap.mp <|
    Relation.ReflTransGen.mono ?_ y m (hfrom y hy hmy)
  rintro u v ⟨hne, hvu, hmem⟩
  simp only [List.mem_map, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq] at hmem
  exact ⟨hne.symm, hvu, by grind⟩

private theorem length_filter_disjoint3 {β : Type*} (l : List β) (p₁ p₂ p₃ : β → Bool)
    (h12 : ∀ x, p₁ x = true → p₂ x = true → False)
    (h13 : ∀ x, p₁ x = true → p₃ x = true → False)
    (h23 : ∀ x, p₂ x = true → p₃ x = true → False) :
    (l.filter p₁).length + (l.filter p₂).length + (l.filter p₃).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons]
    have := h12 x
    have := h13 x
    have := h23 x
    grind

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
  let lo (q : α × α) : α := if r q.1 q.2 then q.1 else q.2
  let hi (q : α × α) : α := if r q.1 q.2 then q.2 else q.1
  have hlo_hi (q : α × α) : r (lo q) (hi q) := by
    have := total_of r q.1 q.2
    grind
  let isLo (q : α × α) : Bool := decide (q.1 ≠ q.2 ∧ r (hi q) m)
  let isHi (q : α × α) : Bool := decide (q.1 ≠ q.2 ∧ r m (lo q))
  let isCross (q : α × α) : Bool :=
    decide ((q.1 ≠ m ∧ r q.1 m ∧ q.2 ≠ m ∧ r m q.2) ∨
      (q.2 ≠ m ∧ r q.2 m ∧ q.1 ≠ m ∧ r m q.1))
  have hcross {q : α × α} (hq : isCross q = true) :
      lo q ≠ m ∧ r (lo q) m ∧ hi q ≠ m ∧ r m (hi q) := by
    simp only [isCross, decide_eq_true_eq] at hq
    rcases hq with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · have hr : r q.1 q.2 := _root_.trans h2 h4
      simp [lo, hi, hr, h1, h2, h3, h4]
    · have hr : ¬ r q.1 q.2 := fun h => h3 (antisymm (_root_.trans h h2) h4)
      simp [lo, hi, hr, h1, h2, h3, h4]
  have hdisj := length_filter_disjoint3 T isLo isHi isCross
    (fun q h1 h2 => by
      simp only [isLo, isHi, decide_eq_true_eq] at h1 h2
      have := antisymm (hlo_hi q) (_root_.trans h1.2 h2.2)
      grind)
    (fun q h1 h3 => (hcross h3).2.2.1 (antisymm (of_decide_eq_true h1).2 (hcross h3).2.2.2))
    (fun q h2 h3 => (hcross h3).1 (antisymm (hcross h3).2.1 (of_decide_eq_true h2).2))
  have hpair {u v : α} (h : SecondMin.ObservedBefore r T u v) :
      ∃ q ∈ T, q.1 ≠ q.2 ∧ lo q = u ∧ hi q = v := by
    obtain ⟨hne, huv, hT | hT⟩ := h
    · exact ⟨(u, v), hT, hne, by simp [lo, hi, huv]⟩
    · have hvu : ¬ r v u := fun h' => hne (antisymm huv h')
      exact ⟨(v, u), hT, hne.symm, by simp [lo, hi, hvu]⟩
  obtain ⟨hcard_lo, hcard_hi⟩ := card_lt_and_gt_of_isOrderStatistic hxs hstat
  have hk_le : k ≤ (T.filter isLo).length := by
    rw [← hcard_lo, ← List.length_map (f := lo)]
    refine Finset.card_le_length_of_subset fun x hx => ?_
    obtain ⟨hxmem, hxm, hrxm⟩ := by simpa only [Finset.mem_filter, List.mem_toFinset] using hx
    obtain rfl | ⟨b, hab, hbm⟩ := Relation.ReflTransGen.cases_head (hlo x hxmem hrxm)
    · exact (hxm rfl).elim
    · obtain ⟨q, hqT, hne, rfl, hhiq⟩ := hpair hab
      exact List.mem_map_of_mem (List.mem_filter.mpr
        ⟨hqT, by simp [isLo, hne, hhiq, rel_of_reflTransGen_observedBefore hbm]⟩)
  have hhi_le : xs.length - 1 - k ≤ (T.filter isHi).length := by
    rw [← hcard_hi, ← List.length_map (f := hi)]
    refine Finset.card_le_length_of_subset fun y hy => ?_
    obtain ⟨hymem, hym, hrmy⟩ := by simpa only [Finset.mem_filter, List.mem_toFinset] using hy
    rcases hhi y hymem hrmy with _ | ⟨hmb, hby⟩
    · exact (hym rfl).elim
    · obtain ⟨q, hqT, hne, hloq, rfl⟩ := hpair hby
      exact List.mem_map_of_mem (List.mem_filter.mpr
        ⟨hqT, by simp [isHi, hne, hloq, rel_of_reflTransGen_observedBefore hmb]⟩)
  have := hstat.lt_length
  have : T.length = p.countQueries oracle := LEQuery.length_queriedPairs oracle p
  exact ⟨m, hm, hstat, by grind⟩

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
