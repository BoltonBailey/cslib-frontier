/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.S2P.Histree
public import CslibFrontier.Computability.Complexity.Classes.S2P.RangeAvoidance

import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Strict linear orderings and the two-tree `Histree` linear order

This module develops finite strict linear order combinators and upgrades Zeyong Li's two-tree
GGM `HistreeDesc` selector (`Cslib.Complexity.HistreeDesc`, `Cslib.Complexity.avoidSelectBits`
[Li2024]) into an exact **strict linear order** (`twoTreeOrderLt`) on fixed-width witness bit
implementing the linear-ordering principle (`LOP`) construction of Korten and Pitassi
[KortenPitassi2024].

## Proof architecture

1. **Finite strict linear order combinators (`IsStrictLinearOrder`):**
   * `exists_unique_min_of_isStrictLinearOrder`: every strict linear order on a nonempty finite
     type has a unique minimum element.
   * `isStrictLinearOrder_pullback`: pulling back a strict linear order along any projection with a
     tie-breaking strict linear order yields a strict linear order.
   * `isStrictLinearOrder_lexProduct`: dependent lexicographic composition of strict linear orders
     is a strict linear order whose unique minimum is the pair of unique minima.
   * `isStrictLinearOrder_firstDiff`: history-dependent first-difference ordering on sequences
     indexed by a finite strict linear order is always a strict linear order.
2. **Single-tree `Histree` strict linear order (`histreeDescLt`, `histreeBitsLt`):**
   * Each well-formed `HistreeDesc` determines an action trace (`label v`, `fail`, `after`) across
     all post-order tree nodes `|u| ≤ d`.
   * Comparing two descriptions at their post-order-first disagreeing node—preferring `.label` over
     `.fail`, lexicographically smaller colliding preimages at internal nodes, and the locally
     resolved target leaf bit via `leafRankLt` at leaves—agrees identically with the polynomial-time
     tree-descent comparator `histreeDescLt` and is therefore a strict linear order.
   * Minimality alone proves that the unique minimum `D*` either fails at a genuine non-image
     `D*.vL ++ D*.vR ∉ Range(C)` or compresses all `2 ^ d` leaves faithfully to the target
     self-reducible function `f`.
3. **Two-tree Range-Avoidance linear order (`twoTreeOrderLt`, `twoTreeExtract`):**
   * Composing the Tree-1 and Tree-2 `Histree` linear orders lexicographically yields a
     polynomial-time strict linear order on `avoidWitnessLen N`-bit strings whose unique minimum
     deterministically extracts a `2 * N`-bit string outside `Range(C)`.

## Main definitions

* `Cslib.Complexity.IsStrictLinearOrder`: irreflexive, transitive, total Boolean relation
  (equivalent to Mathlib's `IsStrictTotalOrder` via `IsStrictLinearOrder.isStrictTotalOrder`).
* `Cslib.Complexity.leafRankLt`: strict linear order on `N`-bit strings preferring the honest leaf.
* `Cslib.Complexity.histreeDescLt`, `Cslib.Complexity.histreeBitsLt`: polynomial-time strict linear
  order on `HistreeDesc` and on fixed-width bit strings (reusing `Cslib.Complexity.evalDesc`).
* `Cslib.Complexity.twoTreeOrderLt`, `Cslib.Complexity.twoTreeExtract`: two-tree strict linear
  order and deterministic non-image extractor for length-doubling maps `C : {0, 1}^N → {0, 1}^{2N}`
  (reusing `Cslib.Complexity.inRangeViaG1` and `Cslib.Complexity.lexFirstNonImage`).

## Main results

* `Cslib.Complexity.exists_unique_min_of_isStrictLinearOrder`
* `Cslib.Complexity.isStrictLinearOrder_pullback`, `Cslib.Complexity.isStrictLinearOrder_lexProduct`
* `Cslib.Complexity.isStrictLinearOrder_firstDiff`
* `Cslib.Complexity.isStrictLinearOrder_histreeBitsLt`
* `Cslib.Complexity.isStrictLinearOrder_twoTreeOrderLt`
* `Cslib.Complexity.twoTreeExtract_min_spec`
* `Cslib.Complexity.computableInPolyTime_twoTreeOrderLt`,
  `Cslib.Complexity.computableInPolyTime_twoTreeExtract`

## References

* [O. Korten and T. Pitassi, *Strong vs. Weak Range Avoidance and the Linear Ordering
  Principle*][KortenPitassi2024]
* [Z. Li, *Symmetric Exponential Time Requires Near-Maximum Circuit Size: Simplified, Truly
  Uniform*][Li2024]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-! ### 1. Finite strict linear orders and combinators -/

/-- A Boolean binary relation `lt` on `α` is a **strict linear order** when it is irreflexive,
transitive, and total (trichotomous on distinct elements). -/
@[expose] def IsStrictLinearOrder {α : Type} (lt : α → α → Bool) : Prop :=
  (∀ x, lt x x = false) ∧
  (∀ x y z, lt x y = true → lt y z = true → lt x z = true) ∧
  (∀ x y, x ≠ y → lt x y = true ∨ lt y x = true)

theorem IsStrictLinearOrder.irrefl {α : Type} {lt : α → α → Bool}
    (h : IsStrictLinearOrder lt) (x : α) : lt x x = false :=
  h.1 x

theorem IsStrictLinearOrder.trans {α : Type} {lt : α → α → Bool}
    (h : IsStrictLinearOrder lt) {x y z : α} (hxy : lt x y = true) (hyz : lt y z = true) :
    lt x z = true :=
  h.2.1 x y z hxy hyz

theorem IsStrictLinearOrder.total {α : Type} {lt : α → α → Bool}
    (h : IsStrictLinearOrder lt) {x y : α} (hne : x ≠ y) :
    lt x y = true ∨ lt y x = true :=
  h.2.2 x y hne

theorem IsStrictLinearOrder.asymm {α : Type} {lt : α → α → Bool}
    (h : IsStrictLinearOrder lt) {x y : α} (hxy : lt x y = true) : lt y x = false :=
  Bool.eq_false_iff.2 fun hyx => Bool.noConfusion ((h.trans hxy hyx).symm.trans (h.irrefl x))

theorem IsStrictLinearOrder.ne_of_lt {α : Type} {lt : α → α → Bool}
    (h : IsStrictLinearOrder lt) {x y : α} (hxy : lt x y = true) : x ≠ y :=
  fun heq => Bool.noConfusion ((heq ▸ hxy).symm.trans (h.irrefl y))

theorem IsStrictLinearOrder.eq_of_not_lt_not_lt {α : Type} {lt : α → α → Bool}
    (h : IsStrictLinearOrder lt) {x y : α} (h1 : lt x y = false) (h2 : lt y x = false) :
    x = y := by
  by_contra hne
  grind [h.total hne]

theorem IsStrictLinearOrder.not_lt_eq_lt_swap {α : Type} {lt : α → α → Bool}
    (h : IsStrictLinearOrder lt) {x y : α} (hne : x ≠ y) : (!lt x y) = lt y x := by
  cases hxy : lt x y
  · exact ((h.total hne).resolve_left fun h' => Bool.noConfusion (hxy.symm.trans h')).symm
  · exact (h.asymm hxy).symm

/-- A Boolean-valued `IsStrictLinearOrder` induces a Mathlib `IsStrictTotalOrder` on
`fun x y => lt x y = true`. -/
theorem IsStrictLinearOrder.isStrictTotalOrder {α : Type} {lt : α → α → Bool}
    (h : IsStrictLinearOrder lt) : IsStrictTotalOrder α (fun x y => lt x y = true) where
  irrefl x hx := Bool.noConfusion (hx.symm.trans (h.irrefl x))
  trans _ _ _ hxy hyz := h.trans hxy hyz
  trichotomous _ _ h1 h2 :=
    h.eq_of_not_lt_not_lt (Bool.eq_false_iff.2 h1) (Bool.eq_false_iff.2 h2)

/-- Any irreflexive, transitive Boolean relation on a nonempty finite set has a minimal element. -/
theorem exists_minimal_of_irrefl_trans {α : Type} {lt : α → α → Bool}
    (hirr : ∀ x, lt x x = false)
    (htrans : ∀ x y z, lt x y = true → lt y z = true → lt x z = true)
    (S : Finset α) (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ y ∈ S, lt y m = false := by
  induction S using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | @cons a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨a, Finset.mem_singleton_self a, fun y hy => Finset.mem_singleton.1 hy ▸ hirr a⟩
    · obtain ⟨m, hm, hmin⟩ := ih hs
      by_cases ham : lt a m = true
      · exact ⟨a, Finset.mem_cons_self a s, fun y hy =>
          (Finset.mem_cons.1 hy).elim (· ▸ hirr a) fun hy' =>
            Bool.eq_false_iff.2 fun hya => by grind [htrans y a m hya ham, hmin y hy']⟩
      · exact ⟨m, Finset.mem_cons_of_mem hm, fun y hy =>
          (Finset.mem_cons.1 hy).elim (· ▸ Bool.eq_false_iff.2 ham) (hmin y)⟩

/-- Every strict linear order on a nonempty finite type has a **unique minimum** element `m`
satisfying `lt m y = true` for all `y ≠ m` and `lt y m = false` for all `y`. -/
theorem exists_unique_min_of_isStrictLinearOrder {α : Type} [Finite α] [Nonempty α]
    {lt : α → α → Bool} (h : IsStrictLinearOrder lt) :
    ∃! m : α, ∀ y : α, lt y m = false := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨m, -, hm⟩ := exists_minimal_of_irrefl_trans h.irrefl (fun _ _ _ => h.trans)
    Finset.univ Finset.univ_nonempty
  exact ⟨m, fun y => hm y (Finset.mem_univ y),
    fun m' hm' => h.eq_of_not_lt_not_lt (hm m' (Finset.mem_univ m')) (hm' m)⟩

/-- At the minimum `m` of a strict linear order, `lt m y = true` for every `y ≠ m`. -/
theorem IsStrictLinearOrder.lt_of_min {α : Type} {lt : α → α → Bool}
    (h : IsStrictLinearOrder lt) {m y : α} (hm : ∀ z, lt z m = false) (hne : y ≠ m) :
    lt m y = true :=
  (h.total hne.symm).resolve_right fun h' => Bool.noConfusion ((hm y).symm.trans h')

/-- `BitString.wordLt` on `BitString m` is a strict linear order. -/
theorem isStrictLinearOrder_wordLt (m : ℕ) :
    IsStrictLinearOrder
      (fun x y : BitString m => BitString.wordLt (List.ofFn x) (List.ofFn y)) := by
  have hiff (x y : BitString m) :
      BitString.wordLt (List.ofFn x) (List.ofFn y) = true ↔
        BitString.binaryValue (List.ofFn x) < BitString.binaryValue (List.ofFn y) :=
    wordLt_iff_binaryValue_lt (by simp)
  exact ⟨fun x => Bool.eq_false_iff.2 fun h => Nat.lt_irrefl _ ((hiff x x).1 h),
    fun x y z hxy hyz => (hiff x z).2 (((hiff x y).1 hxy).trans ((hiff y z).1 hyz)),
    fun x y hne => (Nat.lt_or_gt_of_ne fun heq => hne <| List.ofFn_injective <|
      BitString.binaryValue_injective_of_length_eq (by simp) heq).imp (hiff x y).2 (hiff y x).2⟩

/-- Dependent lexicographic composition of strict linear orders is a strict linear order. -/
theorem isStrictLinearOrder_lexProduct {α β : Type} [DecidableEq α]
    {ltA : α → α → Bool} {ltB : α → β → β → Bool}
    (hA : IsStrictLinearOrder ltA) (hB : ∀ a, IsStrictLinearOrder (ltB a)) :
    IsStrictLinearOrder (fun p q : α × β =>
      ltA p.1 q.1 || (decide (p.1 = q.1) && ltB p.1 p.2 q.2)) := by
  refine ⟨fun p => by simp [hA.irrefl, (hB p.1).irrefl],
    fun ⟨p1, p2⟩ ⟨q1, q2⟩ ⟨r1, r2⟩ hpq hqr => ?_,
    fun ⟨p1, p2⟩ ⟨q1, q2⟩ hne => ?_⟩
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpq hqr ⊢
    rcases hpq with h1 | ⟨rfl, h1⟩ <;> rcases hqr with h2 | ⟨rfl, h2⟩
    · exact Or.inl (hA.trans h1 h2)
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr ⟨rfl, (hB p1).trans h1 h2⟩
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hp1 : p1 = q1
    · subst hp1
      exact ((hB p1).total fun h => hne (congrArg (Prod.mk p1) h)).imp
        (fun h => Or.inr ⟨rfl, h⟩) (fun h => Or.inr ⟨rfl, h⟩)
    · exact (hA.total hp1).imp Or.inl Or.inl

/-- Pulling back a strict linear order `ltB` along `f : α → β` with a tie-breaking strict linear
order `ltA` on equal fibers yields a strict linear order on `α`. -/
theorem isStrictLinearOrder_pullback {α β : Type} [DecidableEq β]
    {ltB : β → β → Bool} {ltA : α → α → Bool}
    (hB : IsStrictLinearOrder ltB) (hA : IsStrictLinearOrder ltA) (f : α → β) :
    IsStrictLinearOrder (fun x y => ltB (f x) (f y) || (decide (f x = f y) && ltA x y)) :=
  let h := isStrictLinearOrder_lexProduct hB (fun _ => hA)
  ⟨fun x => h.irrefl (f x, x),
    fun x y z => h.trans (x := (f x, x)) (y := (f y, y)) (z := (f z, z)),
    fun x y hne => h.total (x := (f x, x)) (y := (f y, y)) fun heq => hne (congrArg Prod.snd heq)⟩

/-- The minimum of a dependent lexicographic product projects to the minima of both components. -/
theorem lexProduct_min_spec {α β : Type} [DecidableEq α]
    {ltA : α → α → Bool} {ltB : α → β → β → Bool}
    {a : α} {b : β}
    (hmin : ∀ q : α × β, (ltA q.1 a || (decide (q.1 = a) && ltB q.1 q.2 b)) = false) :
    (∀ a' : α, ltA a' a = false) ∧ (∀ b' : β, ltB a b' b = false) :=
  ⟨fun a' => (Bool.or_eq_false_iff.1 (hmin (a', b))).1,
    fun b' => (by simpa using hmin (a, b') : ltA a a = false ∧ ltB a b' b = false).2⟩

/-- **History-dependent first-difference strict linear order**: given a finite strict linear order
`(T, ltT)`, an injective trace map `trace : α → T → Act`, and for every `t : T` and prefix history
`h` a strict linear order `localLt t h` on `Act` depending only on `{t' | ltT t' t = true}`, any
Boolean relation `lt` that agrees on distinct `x ≠ y` with `localLt t* (trace x) (trace x t*)
(trace y t*)` at the `ltT`-first disagreement `t*` of `trace x` and `trace y` is a strict linear
order. -/
theorem isStrictLinearOrder_firstDiff {α T Act : Type} [Finite T]
    {ltT : T → T → Bool} (hT : IsStrictLinearOrder ltT)
    (trace : α → T → Act) (hinj : Function.Injective trace)
    (localLt : T → (T → Act) → Act → Act → Bool)
    (hloc_ord : ∀ t h, IsStrictLinearOrder (localLt t h))
    (hloc_hist : ∀ t h₁ h₂ a₁ a₂,
      (∀ t', ltT t' t = true → h₁ t' = h₂ t') → localLt t h₁ a₁ a₂ = localLt t h₂ a₁ a₂)
    {lt : α → α → Bool} (hirr : ∀ x, lt x x = false)
    (hspec : ∀ x y t,
      trace x t ≠ trace y t →
      (∀ t', ltT t' t = true → trace x t' = trace y t') →
      lt x y = localLt t (trace x) (trace x t) (trace y t)) :
    IsStrictLinearOrder lt := by
  classical
  have : Fintype T := Fintype.ofFinite T
  have exists_firstDiff {x y : α} (hne : x ≠ y) :
      ∃ t : T, trace x t ≠ trace y t ∧ ∀ t', ltT t' t = true → trace x t' = trace y t' := by
    obtain ⟨t0, ht0⟩ := Function.ne_iff.1 (hinj.ne hne)
    obtain ⟨t, htS, htmin⟩ := exists_minimal_of_irrefl_trans hT.irrefl (fun _ _ _ => hT.trans)
      (Finset.univ.filter fun t => trace x t ≠ trace y t) ⟨t0, by simp [ht0]⟩
    exact ⟨t, (Finset.mem_filter.1 htS).2, fun t' ht' => by_contra fun hd =>
      Bool.noConfusion ((htmin t' (by simp [hd])).symm.trans ht')⟩
  refine ⟨hirr, fun x y z hxy hyz => ?_, fun x y hne => ?_⟩
  · obtain ⟨t₁, hd₁, hp₁⟩ :=
      exists_firstDiff (x := x) (y := y) fun h => Bool.noConfusion ((h ▸ hxy).symm.trans (hirr y))
    obtain ⟨t₂, hd₂, hp₂⟩ :=
      exists_firstDiff (x := y) (y := z) fun h => Bool.noConfusion ((h ▸ hyz).symm.trans (hirr z))
    rw [hspec x y t₁ hd₁ hp₁] at hxy
    rw [hspec y z t₂ hd₂ hp₂] at hyz
    rcases (eq_or_ne t₁ t₂) with rfl | hne12
    · rw [← hloc_hist t₁ (trace x) (trace y) _ _ hp₁] at hyz
      have hxz := (hloc_ord t₁ (trace x)).trans hxy hyz
      rwa [hspec x z t₁ ((hloc_ord t₁ _).ne_of_lt hxz) fun t' ht' =>
        (hp₁ t' ht').trans (hp₂ t' ht')]
    · rcases hT.total hne12 with h12 | h21
      · rwa [hspec x z t₁ (hp₂ t₁ h12 ▸ hd₁)
          (fun t' ht' => (hp₁ t' ht').trans (hp₂ t' (hT.trans ht' h12))), ← hp₂ t₁ h12]
      · rwa [hspec x z t₂ ((hp₁ t₂ h21).symm ▸ hd₂)
          (fun t' ht' => (hp₁ t' (hT.trans ht' h21)).trans (hp₂ t' ht')), hp₁ t₂ h21,
          hloc_hist t₂ (trace x) (trace y) _ _ fun t' ht' => hp₁ t' (hT.trans ht' h21)]
  · obtain ⟨t, hd, hp⟩ := exists_firstDiff hne
    rw [hspec x y t hd hp, hspec y x t hd.symm fun t' ht' => (hp t' ht').symm,
      hloc_hist t (trace y) (trace x) _ _ fun t' ht' => (hp t' ht').symm]
    exact (hloc_ord t (trace x)).total hd

/-! ### 2. Transparent `Histree` evaluation and action trace -/

/-- Strict linear order on `N`-bit strings preferring the honest leaf `(tb :: 0^(N-1)).take N`
first, and tie-breaking all remaining strings via `BitString.wordLt`. -/
@[expose] def leafRankLt (N : ℕ) (tb : Bool) (a₁ a₂ : List Bool) : Bool :=
  let honest := (tb :: List.replicate (N - 1) false).take N
  if a₁ == honest then a₂ != honest
  else if a₂ == honest then false
  else BitString.wordLt a₁ a₂

theorem isStrictLinearOrder_leafRankLt (N : ℕ) (tb : Bool) :
    IsStrictLinearOrder (fun x y : BitString N => leafRankLt N tb (List.ofFn x) (List.ofFn y)) := by
  let honest := (tb :: List.replicate (N - 1) false).take N
  convert isStrictLinearOrder_pullback (ltB := fun a b : Bool => !a && b)
    ⟨by decide, by decide, by decide⟩ (isStrictLinearOrder_wordLt N)
    (fun x : BitString N => List.ofFn x != honest)
  rename_i x y
  unfold leafRankLt
  by_cases hx : List.ofFn x = honest <;> by_cases hy : List.ofFn y = honest
  · rw [List.ofFn_injective (hx.trans hy.symm), (isStrictLinearOrder_wordLt N).irrefl]
    simp [honest, hy]
  · simp [honest, hx, hy]
  · simp [honest, hx, hy]
  · simp [honest, beq_eq_false_iff_ne.2 hx, beq_eq_false_iff_ne.2 hy, bne_iff_ne.2 hx,
      bne_iff_ne.2 hy]

/-- The action of a `HistreeDesc` at a tree node `u` (`|u| ≤ d`). -/
private inductive HistreeNodeAction (N : ℕ) where
  | label (v : BitString N)
  | fail
  | after
  deriving DecidableEq

/-- Trace of a well-formed `HistreeDesc` on tree nodes `u` of depth `≤ d`. -/
private def histreeAction (C : List Bool → List Bool) (N : ℕ) (D : HistreeDesc)
    (u : List Bool) : HistreeNodeAction N :=
  match evalDesc C N D u with
  | some v => .label (BitString.ofList N v)
  | none => if D.isFailed && decide (D.uPath = u) then .fail else .after

/-- Local strict linear order on `HistreeNodeAction N` at node `u` given target bit `tb`. -/
private def actionLocalLt (N d : ℕ) (u : List Bool) (tb : Bool) :
    HistreeNodeAction N → HistreeNodeAction N → Bool
  | .label v₁, .label v₂ =>
    if u.length == d then leafRankLt N tb (List.ofFn v₁) (List.ofFn v₂)
    else BitString.wordLt (List.ofFn v₁) (List.ofFn v₂)
  | .label _, .fail => true
  | .label _, .after => true
  | .fail, .after => true
  | _, _ => false

private theorem isStrictLinearOrder_actionLocalLt (N d : ℕ) (u : List Bool) (tb : Bool) :
    IsStrictLinearOrder (actionLocalLt N d u tb) := by
  have hV : IsStrictLinearOrder (fun v₁ v₂ : BitString N =>
      if u.length == d then leafRankLt N tb (List.ofFn v₁) (List.ofFn v₂)
      else BitString.wordLt (List.ofFn v₁) (List.ofFn v₂)) := by
    split_ifs
    · exact isStrictLinearOrder_leafRankLt N tb
    · exact isStrictLinearOrder_wordLt N
  exact ⟨fun a => by cases a with | label v => exact hV.irrefl v | fail | after => rfl,
    fun a b c hab hbc => by
      cases a <;> cases b <;> cases c <;> simp only [actionLocalLt] at hab hbc ⊢ <;>
        first | exact hV.trans hab hbc | contradiction,
    fun a b hne => by
      cases a <;> cases b <;>
        first | exact hV.total fun h => hne (congrArg HistreeNodeAction.label h)
              | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hne⟩

private theorem actionLocalLt_of_length_ne {N d : ℕ} {u : List Bool} (hlen : u.length ≠ d)
    (b₁ b₂ : Bool) (a₁ a₂ : HistreeNodeAction N) :
    actionLocalLt N d u b₁ a₁ a₂ = actionLocalLt N d u b₂ a₁ a₂ := by
  cases a₁ <;> cases a₂ <;>
    simp only [actionLocalLt, beq_eq_false_iff_ne.2 hlen, Bool.false_eq_true, ↓reduceIte]

/-- Tree nodes of depth at most `d`, finite via `Σ k : Fin (d + 1), BitString k.1`. -/
private abbrev TreeNode (d : ℕ) := Σ k : Fin (d + 1), BitString k.val

private def treeNodeToList {d : ℕ} (t : TreeNode d) : List Bool := List.ofFn t.2

private theorem length_treeNodeToList_le {d : ℕ} (t : TreeNode d) :
    (treeNodeToList t).length ≤ d :=
  List.length_ofFn ▸ Nat.lt_succ_iff.1 t.1.isLt

private def listToTreeNode {d : ℕ} (u : List Bool) (hu : u.length ≤ d) : TreeNode d :=
  ⟨⟨u.length, Nat.lt_succ_of_le hu⟩, fun i => u[i.val]⟩

private theorem treeNodeToList_listToTreeNode {d : ℕ} (u : List Bool) (hu : u.length ≤ d) :
    treeNodeToList (listToTreeNode u hu) = u :=
  List.ext_getElem (by simp [treeNodeToList, listToTreeNode]) fun _ _ _ => by
    simp [treeNodeToList, listToTreeNode]

private theorem isStrictLinearOrder_postOrderLt_treeNode (d : ℕ) :
    IsStrictLinearOrder (fun t₁ t₂ : TreeNode d =>
      postOrderLt (treeNodeToList t₁) (treeNodeToList t₂)) := by
  refine ⟨fun _ => postOrderLt_irrefl _, fun _ _ _ => postOrderLt_trans,
    fun ⟨k₁, v₁⟩ ⟨k₂, v₂⟩ hne => ?_⟩
  rcases postOrderLt_trichotomy (treeNodeToList ⟨k₁, v₁⟩) (treeNodeToList ⟨k₂, v₂⟩) with h | h | h
  · obtain rfl : k₁ = k₂ := Fin.ext (by simpa [treeNodeToList] using congrArg List.length h)
    exact (hne (Sigma.ext rfl (heq_of_eq (List.ofFn_injective h)))).elim
  · exact Or.inl h
  · exact Or.inr h

private theorem histreeAction_eq_of_evalDesc_eq {C : List Bool → List Bool} {N : ℕ}
    {D₁ D₂ : HistreeDesc} {u : List Bool} (h1 : (evalDesc C N D₁ u).isSome = true)
    (heq : evalDesc C N D₁ u = evalDesc C N D₂ u) :
    histreeAction C N D₁ u = histreeAction C N D₂ u := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h1
  simp [histreeAction, hv, ← heq]

private theorem histreeAction_eq_fail_iff {C : List Bool → List Bool} {N : ℕ}
    {D : HistreeDesc} {u : List Bool} :
    histreeAction C N D u = .fail ↔ D.isFailed = true ∧ D.uPath = u := by
  constructor
  · intro h
    unfold histreeAction at h
    cases he : evalDesc C N D u with
    | some _ =>
      rw [he] at h
      cases h
    | none =>
      rw [he] at h
      split_ifs at h with hc
      simpa using hc
  · rintro ⟨hf, rfl⟩
    have hnone : evalDesc C N D D.uPath = none :=
      Option.not_isSome_iff_eq_none.1 fun hs => by
        simp [isSome_evalDesc_iff, hf, postOrderLt_irrefl] at hs
    simp [histreeAction, hnone, hf]

private theorem evalDesc_eq_of_histreeAction_eq {C : List Bool → List Bool} {N d : ℕ}
    {D₁ D₂ : HistreeDesc} (hD₁ : D₁.wellFormed N d = true) (hD₂ : D₂.wellFormed N d = true)
    {u : List Bool} (h : histreeAction C N D₁ u = histreeAction C N D₂ u) :
    evalDesc C N D₁ u = evalDesc C N D₂ u := by
  cases he1 : evalDesc C N D₁ u <;> cases he2 : evalDesc C N D₂ u <;>
    simp only [histreeAction, he1, he2] at h
  · rfl
  · split_ifs at h
  · split_ifs at h
  · rw [Option.some.injEq, ← BitString.ofFn_ofList (length_of_evalDesc_eq_some hD₁ he1),
      ← BitString.ofFn_ofList (length_of_evalDesc_eq_some hD₂ he2),
      HistreeNodeAction.label.inj h]

/-- `histreeAction` is injective on well-formed `HistreeDesc`s of height `d`. -/
private theorem histreeAction_injective {C : List Bool → List Bool} {N d : ℕ}
    {D₁ D₂ : HistreeDesc} (hD₁ : D₁.wellFormed N d = true) (hD₂ : D₂.wellFormed N d = true)
    (heq : ∀ u : List Bool, u.length ≤ d →
      histreeAction C N D₁ u = histreeAction C N D₂ u) :
    D₁ = D₂ := by
  have hev (u : List Bool) (hu : u.length ≤ d) : evalDesc C N D₁ u = evalDesc C N D₂ u :=
    evalDesc_eq_of_histreeAction_eq hD₁ hD₂ (heq u hu)
  have hfail_imp {A B : HistreeDesc} (hA : A.wellFormed N d = true) (hAf : A.isFailed = true)
      (hAB : ∀ u, u.length ≤ d → histreeAction C N A u = histreeAction C N B u) :
      B.isFailed = true ∧ B.uPath = A.uPath :=
    histreeAction_eq_fail_iff.1 <|
      (hAB A.uPath ((HistreeDesc.wellFormed_iff_of_isFailed_true hAf).1 hA).2.1.le).symm.trans
        (histreeAction_eq_fail_iff.2 ⟨hAf, rfl⟩)
  cases hf₁ : D₁.isFailed <;> cases hf₂ : D₂.isFailed
  · obtain ⟨_, hu₁, hl₁, hvL₁, hvR₁⟩ := (HistreeDesc.wellFormed_iff_of_isFailed_false hf₁).1 hD₁
    obtain ⟨_, hu₂, hl₂, hvL₂, hvR₂⟩ := (HistreeDesc.wellFormed_iff_of_isFailed_false hf₂).1 hD₂
    have hroot := hev [] (Nat.zero_le d)
    simp only [evalDesc_of_isFailed_false hf₁, evalDesc_of_isFailed_false hf₂,
      ggmEval_nil, Option.some.injEq] at hroot
    cases D₁
    cases D₂
    simp_all
  · exact Bool.noConfusion
      ((hfail_imp hD₂ hf₂ fun u hu => (heq u hu).symm).1.symm.trans hf₁)
  · exact Bool.noConfusion ((hfail_imp hD₁ hf₁ heq).1.symm.trans hf₂)
  · obtain ⟨hr₁, hu₁, hls₁, _, _, _⟩ := (HistreeDesc.wellFormed_iff_of_isFailed_true hf₁).1 hD₁
    obtain ⟨hr₂, _, hls₂, _, _, _⟩ := (HistreeDesc.wellFormed_iff_of_isFailed_true hf₂).1 hD₂
    have hu_eq : D₁.uPath = D₂.uPath := (hfail_imp hD₁ hf₁ heq).2.symm
    have hchild (b : Bool) : (if b then D₁.vR else D₁.vL) = (if b then D₂.vR else D₂.vL) := by
      have h := hev (D₁.uPath ++ [b]) (by grind)
      rwa [evalDesc_failed_child hf₁ b, hu_eq, evalDesc_failed_child hf₂ b, Option.some.injEq] at h
    have hvL := hchild false
    have hvR := hchild true
    have hls_eq : D₁.leftSeeds = D₂.leftSeeds :=
      List.ext_getElem (by rw [hls₁, hls₂, hu_eq]) fun idx hi₁ hi₂ => by
        obtain ⟨k, hk, hgk, hck⟩ := exists_index_count_true_eq D₁.uPath idx (hls₁ ▸ hi₁)
        have h := hev (D₁.uPath.take k ++ [false]) (by grind)
        rwa [evalDesc_failed_leftSibling hf₁ hk hgk, hu_eq,
          evalDesc_failed_leftSibling hf₂ (hu_eq ▸ hk) (hu_eq ▸ hgk), ← hu_eq, hck,
          Option.some.injEq, List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] at h
    cases D₁
    cases D₂
    simp_all

/-! ### 3. Polynomial-time `histreeDescLt` and `histreeBitsLt` -/

/-- Polynomial-time strict linear order comparator on well-formed `HistreeDesc`s, parameterized by
a local leaf bit oracle `leafBit : List Bool → HistreeDesc → Bool` (evaluated via `evalDesc`). -/
def histreeDescLt (C : List Bool → List Bool) (N d : ℕ)
    (leafBit : List Bool → HistreeDesc → Bool) (D₁ D₂ : HistreeDesc) : Bool :=
  if !D₁.wellFormed N d || !D₂.wellFormed N d || D₁ == D₂ then false
  else
    let swapped := descStopLt D₂ D₁
    let De := if swapped then D₂ else D₁
    let Dl := if swapped then D₁ else D₂
    let diff := findFirstDiff C N De Dl
    let pickEarly : Bool :=
      if !diff.found then false
      else
        let final := (descentStep C N d)^[d] ⟨false, false, diff.rp, diff.ae, diff.al⟩
        if final.done then final.pickEarly
        else leafRankLt N (leafBit final.cur De) final.ve final.vl
    if swapped then !pickEarly else pickEarly

/-- Fixed-width bit-string strict linear order on `descBitLen N d`-bit encodings of `HistreeDesc`:
well-formed descriptions strictly precede malformed ones, distinct well-formed descriptions are
ordered by `histreeDescLt`, and equal fibers are tie-broken via `BitString.wordLt`. -/
def histreeBitsLt (C : List Bool → List Bool) (N d : ℕ)
    (leafBit : List Bool → HistreeDesc → Bool) (w₁ w₂ : List Bool) : Bool :=
  let D₁ := decodeDesc N d w₁
  let D₂ := decodeDesc N d w₂
  let wf₁ := D₁.wellFormed N d
  let wf₂ := D₂.wellFormed N d
  if wf₁ && !wf₂ then true
  else if !wf₁ && wf₂ then false
  else if wf₁ && wf₂ then
    if D₁ == D₂ then BitString.wordLt w₁ w₂
    else histreeDescLt C N d leafBit D₁ D₂
  else BitString.wordLt w₁ w₂

/-! ### Correctness of `histreeDescLt` via first-difference alignment -/

/-- On leaves of equal length `d`, `postOrderLt j' j = true` iff
`BitString.binaryValue j' < BitString.binaryValue j`. -/
theorem postOrderLt_iff_binaryValue_lt {j' j : List Bool} (hlen : j'.length = j.length) :
    postOrderLt j' j = true ↔ BitString.binaryValue j' < BitString.binaryValue j := by
  rw [← wordLt_iff_binaryValue_lt hlen]
  simp [postOrderLt, BitString.wordLt, hlen]

/-- Key alignment theorem: if `leafBit` depends only on strictly earlier leaves in `evalDesc`,
then `histreeDescLt` on well-formed `HistreeDesc`s agrees with `actionLocalLt` at the
post-order-first disagreeing node `u`. -/
private theorem histreeDescLt_eq_actionLocalLt {C : List Bool → List Bool} {N d : ℕ}
    {leafBit : List Bool → HistreeDesc → Bool}
    (hleaf_hist : ∀ (j : List Bool) (D₁ D₂ : HistreeDesc),
      j.length = d →
      (∀ j' : List Bool, j'.length = d → BitString.binaryValue j' < BitString.binaryValue j →
        evalDesc C N D₁ j' = evalDesc C N D₂ j') →
      leafBit j D₁ = leafBit j D₂)
    {D₁ D₂ : HistreeDesc} (hD₁ : D₁.wellFormed N d = true) (hD₂ : D₂.wellFormed N d = true)
    {u : List Bool} (hu : u.length ≤ d)
    (hdiff : histreeAction C N D₁ u ≠ histreeAction C N D₂ u)
    (hprev : ∀ v : List Bool, v.length ≤ d → postOrderLt v u = true →
      histreeAction C N D₁ v = histreeAction C N D₂ v) :
    histreeDescLt C N d leafBit D₁ D₂ =
      actionLocalLt N d u (leafBit u D₁) (histreeAction C N D₁ u) (histreeAction C N D₂ u) := by
  have hne : D₁ ≠ D₂ := fun heq => hdiff (by rw [heq])
  wlog hle : descStopLt D₂ D₁ = false generalizing D₁ D₂
  · have hsw := Bool.eq_true_of_not_eq_false hle
    have hle' := descStopLt_asymm hsw
    rw [show histreeDescLt C N d leafBit D₁ D₂ = !histreeDescLt C N d leafBit D₂ D₁ by
          simp [histreeDescLt, hD₁, hD₂, beq_eq_false_iff_ne.2 hne, beq_eq_false_iff_ne.2 hne.symm,
            hsw, hle'],
      this hD₂ hD₁ hdiff.symm (fun v hv hlt => (hprev v hv hlt).symm) hne.symm hle',
      (isStrictLinearOrder_actionLocalLt N d u (leafBit u D₂)).not_lt_eq_lt_swap hdiff.symm]
    by_cases hlen : u.length = d
    · exact congrArg (actionLocalLt N d u · _ _) <|
        hleaf_hist u D₂ D₁ hlen fun j' hj' hbv =>
          evalDesc_eq_of_histreeAction_eq hD₂ hD₁
            (hprev j' hj'.le ((postOrderLt_iff_binaryValue_lt (hj'.trans hlen.symm)).2 hbv)).symm
    · exact actionLocalLt_of_length_ne hlen _ _ _ _
  unfold histreeDescLt
  simp only [hD₁, hD₂, Bool.not_true, Bool.false_or, beq_eq_false_iff_ne.2 hne, hle,
    Bool.false_eq_true, ↓reduceIte]
  have huniq_first {u0 : List Bool} (hu0 : u0.length ≤ d)
      (hd0 : histreeAction C N D₁ u0 ≠ histreeAction C N D₂ u0)
      (hp0 : ∀ v, v.length ≤ d → postOrderLt v u0 = true →
        histreeAction C N D₁ v = histreeAction C N D₂ v) : u0 = u :=
    (postOrderLt_trichotomy u0 u).elim id fun h =>
      h.elim (fun hlt => absurd (hprev u0 hu0 hlt) hd0) (fun hgt => absurd (hp0 u hu hgt) hdiff)
  set diff := findFirstDiff C N D₁ D₂
  cases hfound : diff.found
  · obtain ⟨hfe, hu_lt_d, hagree_all_some, vl, hvl⟩ :=
      findFirstDiff_not_found_spec hD₁ hD₂ hne hle hfound
    have hfail_e : histreeAction C N D₁ D₁.uPath = .fail := histreeAction_eq_fail_iff.2 ⟨hfe, rfl⟩
    have hlbl_l : histreeAction C N D₂ D₁.uPath = .label (BitString.ofList N vl) := by
      simp [histreeAction, hvl]
    have hu_eq : D₁.uPath = u :=
      huniq_first hu_lt_d.le (by simp [hfail_e, hlbl_l]) fun v _ hlt =>
        let hs := (isSome_evalDesc_iff v).2 (Or.inr hlt)
        histreeAction_eq_of_evalDesc_eq hs (hagree_all_some v hs)
    simp [← hu_eq, hfail_e, hlbl_l, actionLocalLt]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hrp_len, he_rp, hl_rp, hne_rp, hbefore_rp⟩ := findFirstDiff_found_spec hD₁ hle hfound
    obtain ⟨hlen_f, he_f, hl_f, hne_f, hbefore_f, hdone_f, hnd_f⟩ :=
      descentStep_final_spec hrp_len he_rp hl_rp hne_rp hbefore_rp
    set final := (descentStep C N d)^[d] ⟨false, false, diff.rp, diff.ae, diff.al⟩
    have hcur_eq : final.cur = u := huniq_first hlen_f
      (fun hact => hne_f (Option.some.inj
        (he_f.symm.trans ((evalDesc_eq_of_histreeAction_eq hD₁ hD₂ hact).trans hl_f))))
      (fun v hv hlt =>
        let ⟨hs_e, heq⟩ := hbefore_f v hv hlt
        histreeAction_eq_of_evalDesc_eq hs_e heq)
    cases hdone_val : final.done
    · simp [← hcur_eq, histreeAction, he_f, hl_f, actionLocalLt, hnd_f hdone_val,
        BitString.ofFn_ofList (length_of_evalDesc_eq_some hD₁ he_f),
        BitString.ofFn_ofList (length_of_evalDesc_eq_some hD₂ hl_f)]
    · obtain ⟨hlt_d, _, hpick⟩ := hdone_f hdone_val
      simp [← hcur_eq, histreeAction, he_f, hl_f, actionLocalLt, hpick,
        show final.cur.length ≠ d by omega,
        BitString.ofFn_ofList (length_of_evalDesc_eq_some hD₁ he_f),
        BitString.ofFn_ofList (length_of_evalDesc_eq_some hD₂ hl_f)]

/-- Well-formed `HistreeDesc`s form a strict linear order under `histreeDescLt` whenever `leafBit`
depends only on strictly lex-earlier leaves. -/
theorem isStrictLinearOrder_histreeDescLt {C : List Bool → List Bool} {N d : ℕ}
    {leafBit : List Bool → HistreeDesc → Bool}
    (hleaf_hist : ∀ (j : List Bool) (D₁ D₂ : HistreeDesc),
      j.length = d →
      (∀ j' : List Bool, j'.length = d → BitString.binaryValue j' < BitString.binaryValue j →
        evalDesc C N D₁ j' = evalDesc C N D₂ j') →
      leafBit j D₁ = leafBit j D₂) :
    IsStrictLinearOrder (fun D₁ D₂ : {D : HistreeDesc // D.wellFormed N d = true} =>
      histreeDescLt C N d leafBit D₁.val D₂.val) := by
  classical
  let WF := {D : HistreeDesc // D.wellFormed N d = true}
  let trace : WF → TreeNode d → HistreeNodeAction N :=
    fun D t => histreeAction C N D.val (treeNodeToList t)
  let agrees (t : TreeNode d) (h : TreeNode d → HistreeNodeAction N) (D : WF) : Prop :=
    ∀ t' : TreeNode d, postOrderLt (treeNodeToList t') (treeNodeToList t) = true →
      trace D t' = h t'
  have hinj : Function.Injective trace := fun D₁ D₂ h =>
    Subtype.ext (histreeAction_injective D₁.property D₂.property fun u hu => by
      simpa [trace, treeNodeToList_listToTreeNode] using congrFun h (listToTreeNode u hu))
  have hleaf_trace {D₁ D₂ : WF} {t : TreeNode d} (ht : (treeNodeToList t).length = d)
      (h : agrees t (trace D₂) D₁) :
      leafBit (treeNodeToList t) D₁.val = leafBit (treeNodeToList t) D₂.val :=
    hleaf_hist _ D₁.val D₂.val ht fun j' hj' hbv =>
      evalDesc_eq_of_histreeAction_eq D₁.property D₂.property <| by
        simpa [trace, treeNodeToList_listToTreeNode] using
          h (listToTreeNode j' hj'.le)
            (by rwa [treeNodeToList_listToTreeNode,
              postOrderLt_iff_binaryValue_lt (hj'.trans ht.symm)])
  let bitOfHist (t : TreeNode d) (h : TreeNode d → HistreeNodeAction N) : Bool :=
    if hex : ∃ D : WF, agrees t h D then leafBit (treeNodeToList t) (Classical.choose hex).val
    else false
  refine isStrictLinearOrder_firstDiff (isStrictLinearOrder_postOrderLt_treeNode d) trace hinj
    (fun t h => actionLocalLt N d (treeNodeToList t) (bitOfHist t h))
    (fun t h => isStrictLinearOrder_actionLocalLt N d (treeNodeToList t) (bitOfHist t h))
    (fun t h₁ h₂ a₁ a₂ hhist => ?_) (fun D => by simp [histreeDescLt]) (fun D₁ D₂ t hd hp => ?_)
  · by_cases hlen : (treeNodeToList t).length = d
    · dsimp only [bitOfHist]
      split_ifs with h1 h2 h2
      · exact congrArg (actionLocalLt N d (treeNodeToList t) · a₁ a₂) <|
          hleaf_trace hlen fun t' ht' =>
            ((Classical.choose_spec h1 t' ht').trans (hhist t' ht')).trans
              (Classical.choose_spec h2 t' ht').symm
      · exact h1.elim fun D hD => absurd ⟨D, fun t' ht' => (hD t' ht').trans (hhist t' ht')⟩ h2
      · exact h2.elim fun D hD => absurd ⟨D, fun t' ht' => (hD t' ht').trans (hhist t' ht').symm⟩ h1
      · rfl
    · exact actionLocalLt_of_length_ne hlen _ _ a₁ a₂
  · rw [histreeDescLt_eq_actionLocalLt hleaf_hist D₁.property D₂.property
      (length_treeNodeToList_le t) hd fun v hv hlt => by
        simpa [trace, treeNodeToList_listToTreeNode] using
          hp (listToTreeNode v hv) (by rwa [treeNodeToList_listToTreeNode])]
    by_cases hlen : (treeNodeToList t).length = d
    · have hex : ∃ D' : WF, agrees t (trace D₁) D' := ⟨D₁, fun _ _ => rfl⟩
      exact congrArg (actionLocalLt N d (treeNodeToList t) · _ _) <| by
        simpa only [bitOfHist, dite_eq_left hex] using
          (hleaf_trace hlen (Classical.choose_spec hex)).symm
    · exact actionLocalLt_of_length_ne hlen _ _ _ _

/-- Fixed-width `histreeBitsLt` is a strict linear order on `BitString (descBitLen N d)`. -/
theorem isStrictLinearOrder_histreeBitsLt {C : List Bool → List Bool} {N d : ℕ}
    {leafBit : List Bool → HistreeDesc → Bool}
    (hleaf_hist : ∀ (j : List Bool) (D₁ D₂ : HistreeDesc),
      j.length = d →
      (∀ j' : List Bool, j'.length = d → BitString.binaryValue j' < BitString.binaryValue j →
        evalDesc C N D₁ j' = evalDesc C N D₂ j') →
      leafBit j D₁ = leafBit j D₂) :
    IsStrictLinearOrder (fun w₁ w₂ : BitString (descBitLen N d) =>
      histreeBitsLt C N d leafBit (List.ofFn w₁) (List.ofFn w₂)) := by
  let proj : BitString (descBitLen N d) → Option {D : HistreeDesc // D.wellFormed N d = true} :=
    fun w =>
      let D := decodeDesc N d (List.ofFn w)
      if h : D.wellFormed N d = true then some ⟨D, h⟩ else none
  let ltOpt : Option {D : HistreeDesc // D.wellFormed N d = true} →
      Option {D : HistreeDesc // D.wellFormed N d = true} → Bool
    | some D₁, some D₂ => histreeDescLt C N d leafBit D₁.val D₂.val
    | some _, none => true
    | none, _ => false
  have hordD := isStrictLinearOrder_histreeDescLt (C := C) (N := N) (d := d) hleaf_hist
  have hordOpt : IsStrictLinearOrder ltOpt :=
    ⟨fun x => by cases x with | none => rfl | some D => exact hordD.irrefl D,
     fun x y z hxy hyz => by
       cases x <;> cases y <;> cases z <;> simp only [ltOpt] at hxy hyz ⊢ <;>
         first | exact hordD.trans hxy hyz | contradiction,
     fun x y hne => by
       cases x <;> cases y <;>
         first | exact hordD.total fun h => hne (congrArg some h)
               | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hne⟩
  convert isStrictLinearOrder_pullback hordOpt (isStrictLinearOrder_wordLt (descBitLen N d)) proj
  rename_i w₁ w₂
  unfold histreeBitsLt
  dsimp only [proj]
  by_cases h1 : (decodeDesc N d (List.ofFn w₁)).wellFormed N d = true <;>
    by_cases h2 : (decodeDesc N d (List.ofFn w₂)).wellFormed N d = true
  · simp only [h1, h2, Bool.not_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
      ↓reduceIte, dite_eq_left, ltOpt, Option.some.injEq, Subtype.mk.injEq]
    by_cases heqD : decodeDesc N d (List.ofFn w₁) = decodeDesc N d (List.ofFn w₂)
    · simp [heqD, hordD.irrefl ⟨_, h2⟩]
    · simp [beq_eq_false_iff_ne.2 heqD, decide_eq_false heqD]
  · simp [h1, Bool.eq_false_iff.2 h2, ltOpt]
  · simp [Bool.eq_false_iff.2 h1, h2, ltOpt]
  · simp [Bool.eq_false_iff.2 h1, Bool.eq_false_iff.2 h2, ltOpt]

/-! ### Minimality characterization of `histreeBitsLt` -/

/-- At any minimum `w*` of `histreeBitsLt`, `D* := decodeDesc N d w*` is well-formed and minimal
under `histreeDescLt` among all well-formed `HistreeDesc`s. -/
theorem decodeDesc_min_histreeBitsLt {C : List Bool → List Bool} {N d : ℕ}
    {leafBit : List Bool → HistreeDesc → Bool}
    {wstar : BitString (descBitLen N d)}
    (hmin : ∀ w' : BitString (descBitLen N d),
      histreeBitsLt C N d leafBit (List.ofFn w') (List.ofFn wstar) = false) :
    let Dstar := decodeDesc N d (List.ofFn wstar)
    Dstar.wellFormed N d = true ∧
      ∀ D' : HistreeDesc, D'.wellFormed N d = true →
        histreeDescLt C N d leafBit D' Dstar = false := by
  intro Dstar
  have hex_dec {D : HistreeDesc} (hD : D.wellFormed N d = true) :
      ∃ w : BitString (descBitLen N d), decodeDesc N d (List.ofFn w) = D :=
    ⟨BitString.ofList (descBitLen N d) (encodeDesc N d D), by
      rw [BitString.ofFn_ofList (length_encodeDesc hD)]
      simpa only [List.append_nil] using decodeDesc_encodeDesc_append hD []⟩
  have hwf_star : Dstar.wellFormed N d = true := by
    by_contra hbad
    have hwf0 : (HistreeDesc.inRange (List.replicate N false)).wellFormed N d = true := by
      simp [HistreeDesc.wellFormed, HistreeDesc.inRange]
    obtain ⟨w0, hdec0⟩ := hex_dec hwf0
    have h := hmin w0
    simp [histreeBitsLt, hdec0, hwf0, Dstar, Bool.eq_false_iff.2 hbad] at h
  refine ⟨hwf_star, fun D' hD' => ?_⟩
  by_cases heq : D' = Dstar
  · simp [heq, histreeDescLt]
  · obtain ⟨w', hdec'⟩ := hex_dec hD'
    simpa [histreeBitsLt, hdec', hD', Dstar, hwf_star, beq_eq_false_iff_ne.2 heq] using hmin w'

private theorem not_actionLocalLt_of_min {C : List Bool → List Bool} {N d : ℕ}
    {leafBit : List Bool → HistreeDesc → Bool}
    (hleaf_hist : ∀ (j : List Bool) (D₁ D₂ : HistreeDesc),
      j.length = d →
      (∀ j' : List Bool, j'.length = d → BitString.binaryValue j' < BitString.binaryValue j →
        evalDesc C N D₁ j' = evalDesc C N D₂ j') →
      leafBit j D₁ = leafBit j D₂)
    {Dstar D' : HistreeDesc} (hDstar : Dstar.wellFormed N d = true)
    (hD' : D'.wellFormed N d = true)
    (hmin : histreeDescLt C N d leafBit D' Dstar = false)
    {u0 : List Bool} (hu0 : u0.length ≤ d)
    (hagree : ∀ u : List Bool, u.length ≤ d → postOrderLt u u0 = true →
      (evalDesc C N Dstar u).isSome = true ∧ evalDesc C N D' u = evalDesc C N Dstar u)
    (hbetter : actionLocalLt N d u0 (leafBit u0 D')
      (histreeAction C N D' u0) (histreeAction C N Dstar u0) = true) : False :=
  Bool.noConfusion <| hmin.symm.trans <|
    (histreeDescLt_eq_actionLocalLt hleaf_hist hD' hDstar hu0
      ((isStrictLinearOrder_actionLocalLt N d u0 (leafBit u0 D')).ne_of_lt hbetter)
      fun u hu hlt =>
        let ⟨hs, heq⟩ := hagree u hu hlt
        histreeAction_eq_of_evalDesc_eq (heq ▸ hs) heq).trans hbetter

/-- Construct a well-formed failed description at `p` overriding child `p ++ [b]` to `val` while
matching `Dstar` on every node strictly post-order before `p ++ [b]` outside the proper subtree of
`p ++ [b]`. -/
private theorem exists_failed_override {C : List Bool → List Bool} {N d : ℕ}
    {Dstar : HistreeDesc} {p val : List Bool} (b : Bool)
    (hDstar : Dstar.wellFormed N d = true) (hp_lt : p.length < d) (hval : val.length = N)
    (hdom : ∀ u : List Bool, postOrderLt u (p ++ [b]) = true →
      (evalDesc C N Dstar u).isSome = true) :
    ∃ D' : HistreeDesc,
      D'.wellFormed N d = true ∧
      evalDesc C N D' (p ++ [b]) = some val ∧
      ∀ u : List Bool, postOrderLt u (p ++ [b]) = true →
        (∀ c : Bool, ¬((p ++ [b] ++ [c]) <+: u)) →
        evalDesc C N D' u = evalDesc C N Dstar u := by
  classical
  have hcnt_lt {k₁ k₂ : ℕ} (h12 : k₁ < k₂) (hk₂ : k₂ ≤ p.length) (hg : p.getD k₁ false = true) :
      (p.take k₁).count true < (p.take k₂).count true := by
    have h1 : k₁ < (p.take k₂).length := by grind
    have hgk : (p.take k₂)[k₁] = true := by
      simpa [List.getElem?_eq_getElem (by omega : k₁ < p.length)] using hg
    conv_rhs => rw [← List.take_append_drop k₁ (p.take k₂), List.drop_eq_getElem_cons h1, hgk]
    simp [List.count_append, List.take_take, Nat.min_eq_left h12.le]
  have hleft_some {k : ℕ} (hk : k < p.length) (hgk : p.getD k false = true) :
      (evalDesc C N Dstar (p.take k ++ [false])).isSome = true :=
    hdom _ ((postOrderLt_iff_prefix_cases _ _).1 (Or.inl ⟨k, by grind,
      by rwa [List.getD_append _ _ _ _ hk], by rw [List.take_append_of_le_length hk.le]⟩))
  let idxK (i : Fin (p.count true)) : ℕ := (exists_index_count_true_eq p i.val i.isLt).choose
  let ls : List (List Bool) := List.ofFn fun i =>
    (evalDesc C N Dstar (p.take (idxK i) ++ [false])).getD []
  have hls_all : ls.all (fun s => decide (s.length = N)) = true :=
    List.all_eq_true.2 fun _ hs => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hs
      obtain ⟨hk, hgk, _⟩ := (exists_index_count_true_eq p i.val i.isLt).choose_spec
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hleft_some (k := idxK i) hk hgk)
      simpa [hv] using length_of_evalDesc_eq_some hDstar hv
  have hls_eq {k : ℕ} (hk : k < p.length) (hgk : p.getD k false = true) :
      evalDesc C N Dstar (p.take k ++ [false]) = some (ls.getD ((p.take k).count true) []) := by
    have hi : (p.take k).count true < p.count true := by
      simpa [List.take_length] using hcnt_lt hk le_rfl hgk
    obtain ⟨hk', hgk', hcnt'⟩ := (exists_index_count_true_eq p _ hi).choose_spec
    have heq : idxK ⟨(p.take k).count true, hi⟩ = k :=
      (lt_trichotomy _ k).elim (fun h => absurd hcnt' (ne_of_lt (hcnt_lt h hk.le hgk')))
        fun h => h.elim id fun h => absurd hcnt'.symm (ne_of_lt (hcnt_lt h hk'.le hgk))
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hleft_some hk hgk)
    simp [ls, hi, heq, hv]
  let vL' := if b then (evalDesc C N Dstar (p ++ [false])).getD [] else val
  let vR' := if b then val else List.replicate N false
  have hvL_eq (hb : b = true) : evalDesc C N Dstar (p ++ [false]) = some vL' := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hdom (p ++ [false])
      ((postOrderLt_iff_prefix_cases _ _).1 (Or.inl ⟨p.length, by simp, by simp [hb], by simp⟩)))
    simp [vL', hb, hv]
  let D' := HistreeDesc.failed p ls vL' vR'
  refine ⟨D', ?_, by cases hb : b <;> simpa [D', HistreeDesc.failed, vL', vR', hb] using
      evalDesc_failed_child (C := C) (N := N) (D := D') rfl b, fun u hlt hnc => ?_⟩
  · cases hb : b
    · simp [D', HistreeDesc.failed, HistreeDesc.wellFormed, vL', vR', ls, hb, hp_lt, hls_all, hval]
    · simp [D', HistreeDesc.failed, HistreeDesc.wellFormed, vR', ls, hb, hp_lt, hls_all, hval,
        length_of_evalDesc_eq_some hDstar (hvL_eq hb)]
  · rcases (postOrderLt_iff_prefix_cases u (p ++ [b])).2 hlt with
      ⟨k, hk, hgk, ⟨π, rfl⟩⟩ | hpre | hpre
    · rcases Nat.lt_succ_iff_lt_or_eq.1 (by simpa using hk) with hkp | rfl
      · have hgk' : p.getD k false = true := by rwa [List.getD_append _ _ _ _ hkp] at hgk
        rw [List.take_append_of_le_length hkp.le]
        exact (evalDesc_append (evalDesc_failed_leftSibling (D := D') rfl hkp hgk') π).trans
          (evalDesc_append (hls_eq hkp hgk') π).symm
      · rw [List.take_left]
        exact (evalDesc_append (evalDesc_failed_child (D := D') rfl false) π).trans
          (evalDesc_append (hvL_eq (by simpa using hgk)) π).symm
    all_goals exact absurd hpre (hnc _)

/-- If the minimum `D*` of `histreeDescLt` has `D*.isFailed = true`, then `D*.vL ++ D*.vR` is
guaranteed to lie outside `Range(C)`. -/
theorem histreeDescLt_min_failed_not_in_range {C : List Bool → List Bool} {N d : ℕ}
    (hC : ∀ x, x.length = N → (C x).length = 2 * N)
    {leafBit : List Bool → HistreeDesc → Bool}
    (hleaf_hist : ∀ (j : List Bool) (D₁ D₂ : HistreeDesc),
      j.length = d →
      (∀ j' : List Bool, j'.length = d → BitString.binaryValue j' < BitString.binaryValue j →
        evalDesc C N D₁ j' = evalDesc C N D₂ j') →
      leafBit j D₁ = leafBit j D₂)
    {Dstar : HistreeDesc} (hDstar : Dstar.wellFormed N d = true)
    (hmin : ∀ D' : HistreeDesc, D'.wellFormed N d = true →
      histreeDescLt C N d leafBit D' Dstar = false)
    (hfail : Dstar.isFailed = true) :
    (Dstar.vL ++ Dstar.vR).length = 2 * N ∧
      ∀ x : List Bool, x.length = N → C x ≠ Dstar.vL ++ Dstar.vR := by
  obtain ⟨_, hu_lt, _, _, hvL_len, hvR_len⟩ :=
    (HistreeDesc.wellFormed_iff_of_isFailed_true hfail).1 hDstar
  refine ⟨by grind, fun s hs hCs => ?_⟩
  have hgStep (c : Bool) : ggmStep C N s c = if c then Dstar.vR else Dstar.vL := by
    unfold ggmStep
    rw [clampOut_eq (hC s hs), hCs]
    cases c <;> simp [List.take_left' hvL_len, List.drop_left' hvL_len]
  obtain ⟨D', hD', hD'_u, hagree_nc⟩ :
      ∃ D' : HistreeDesc, D'.wellFormed N d = true ∧ evalDesc C N D' Dstar.uPath = some s ∧
        ∀ u : List Bool, postOrderLt u Dstar.uPath = true →
          (∀ c : Bool, ¬((Dstar.uPath ++ [c]) <+: u)) →
          evalDesc C N D' u = evalDesc C N Dstar u := by
    cases hu : Dstar.uPath using List.reverseRecOn with
    | nil =>
      refine ⟨HistreeDesc.inRange s, by simp [HistreeDesc.wellFormed, HistreeDesc.inRange, hs],
        by simp [evalDesc_of_isFailed_false, HistreeDesc.inRange, ggmEval_nil], fun u hlt hnc => ?_⟩
      cases u with
      | nil => exact Bool.noConfusion ((postOrderLt_irrefl []).symm.trans hlt)
      | cons c rest => exact absurd ⟨rest, rfl⟩ (hnc c)
    | append_singleton p b =>
      exact exists_failed_override (C := C) (Dstar := Dstar) b hDstar (by grind) hs fun u hlt =>
        (isSome_evalDesc_iff u).2 (Or.inr (hu ▸ hlt))
  have hbet : actionLocalLt N d Dstar.uPath (leafBit Dstar.uPath D')
      (histreeAction C N D' Dstar.uPath) (histreeAction C N Dstar Dstar.uPath) = true := by
    rw [histreeAction_eq_fail_iff.2 ⟨hfail, rfl⟩]
    simp [histreeAction, hD'_u, actionLocalLt]
  refine not_actionLocalLt_of_min hleaf_hist hDstar hD' (hmin D' hD') hu_lt.le
    (fun u _ hlt => ⟨(isSome_evalDesc_iff u).2 (Or.inr hlt), ?_⟩) hbet
  by_cases hch : ∃ c : Bool, (Dstar.uPath ++ [c]) <+: u
  · obtain ⟨c, π, rfl⟩ := hch
    have h1 : evalDesc C N D' (Dstar.uPath ++ [c]) = some (if c then Dstar.vR else Dstar.vL) := by
      rw [evalDesc_append hD'_u [c]]
      simp [ggmEval, hgStep c]
    rw [evalDesc_append h1 π, evalDesc_append (evalDesc_failed_child hfail c) π]
  · exact hagree_nc u hlt fun c hc => hch ⟨c, hc⟩

/-- If the minimum `D*` of `histreeDescLt` has `D*.isFailed = false` (and `1 ≤ d`), then
`ggmEval C N D*.rootSeed j` equals the honest leaf `(leafBit j D* :: 0^(N-1)).take N` on every
`d`-bit leaf `j`. -/
theorem histreeDescLt_min_inRange_eval {C : List Bool → List Bool} {N d : ℕ} (hd : 1 ≤ d)
    {leafBit : List Bool → HistreeDesc → Bool}
    (hleaf_hist : ∀ (j : List Bool) (D₁ D₂ : HistreeDesc),
      j.length = d →
      (∀ j' : List Bool, j'.length = d → BitString.binaryValue j' < BitString.binaryValue j →
        evalDesc C N D₁ j' = evalDesc C N D₂ j') →
      leafBit j D₁ = leafBit j D₂)
    {Dstar : HistreeDesc} (hDstar : Dstar.wellFormed N d = true)
    (hmin : ∀ D' : HistreeDesc, D'.wellFormed N d = true →
      histreeDescLt C N d leafBit D' Dstar = false)
    (hnf : Dstar.isFailed = false) :
    ∀ j : List Bool, j.length = d →
      ggmEval C N Dstar.rootSeed j = (leafBit j Dstar :: List.replicate (N - 1) false).take N := by
  intro j hj
  by_contra hne
  obtain ⟨hr_len, _⟩ := (HistreeDesc.wellFormed_iff_of_isFailed_false hnf).1 hDstar
  cases hj_rev : j using List.reverseRecOn with
  | nil => grind
  | append_singleton p b =>
    let honest := (leafBit j Dstar :: List.replicate (N - 1) false).take N
    have hhon_len : honest.length = N := by
      simp only [honest, List.length_take, List.length_cons, List.length_replicate]
      omega
    obtain ⟨D', hD', hD'_j, hagree_nc⟩ :=
      exists_failed_override (C := C) (Dstar := Dstar) (p := p) b
        hDstar (by grind) hhon_len fun _ _ => (isSome_evalDesc_iff _).2 (Or.inl hnf)
    rw [← hj_rev] at hD'_j hagree_nc
    have hagree (u : List Bool) (hu : u.length ≤ d) (hlt : postOrderLt u j = true) :
        evalDesc C N D' u = evalDesc C N Dstar u :=
      hagree_nc u hlt fun c ⟨π, hπ⟩ => by
        have hlen := congrArg List.length hπ
        grind
    have hbit_eq : leafBit j D' = leafBit j Dstar :=
      hleaf_hist j D' Dstar hj fun j' hj' hbv =>
        hagree j' hj'.le ((postOrderLt_iff_binaryValue_lt (hj'.trans hj.symm)).2 hbv)
    refine not_actionLocalLt_of_min hleaf_hist hDstar hD' (hmin D' hD') hj.le
      (fun u hu hlt => ⟨(isSome_evalDesc_iff u).2 (Or.inl hnf), hagree u hu hlt⟩) ?_
    simp [histreeAction, hD'_j, evalDesc_of_isFailed_false hnf, hbit_eq, actionLocalLt, hj,
      BitString.ofFn_ofList hhon_len, BitString.ofFn_ofList (length_ggmEval hr_len j),
      leafRankLt, honest, bne_iff_ne.2 hne]

/-! ### 4. Two-tree strict linear order for Range Avoidance -/

/-- **Two-tree strict linear order** on `avoidWitnessLen N`-bit strings for a length-doubling map
`C : {0, 1}^N → {0, 1}^{2N}` [KortenPitassi2024]: lexicographic product of the Tree-1 and Tree-2
`Histree` strict linear orders. -/
def twoTreeOrderLt (C : List Bool → List Bool) (N : ℕ) (w₁ w₂ : List Bool) : Bool :=
  let L := descBitLen N (4 * N)
  let a₁ := w₁.take L
  let a₂ := w₂.take L
  let b₁ := w₁.drop L
  let b₂ := w₂.drop L
  histreeBitsLt C N (4 * N) (leafBit1 C N) a₁ a₂ ||
    (decide (a₁ = a₂) &&
      histreeBitsLt C N (4 * N) (leafBit2 C N (decodeDesc N (4 * N) a₁).rootSeed) b₁ b₂)

/-- Deterministic non-image extractor from a single `avoidWitnessLen N`-bit witness string. -/
def twoTreeExtract (C : List Bool → List Bool) (N : ℕ) (w : List Bool) : List Bool :=
  let L := descBitLen N (4 * N)
  let D₁ := decodeDesc N (4 * N) (w.take L)
  if D₁.isFailed then D₁.vL ++ D₁.vR
  else
    let D₂ := decodeDesc N (4 * N) (w.drop L)
    if D₂.isFailed then D₂.vL ++ D₂.vR
    else lexFirstNonImage C N D₂.rootSeed

private theorem evalDesc_unary_child_eq {C : List Bool → List Bool} {N K r : ℕ}
    {D₁ D₂ : HistreeDesc} {head u tail j : List Bool}
    (hj : j.length = 4 * N) (hsplit : j = head ++ u ++ tail)
    (hu_eq : u = List.replicate (K - r) false ++ List.replicate r true)
    (hr1 : 1 ≤ r) (hrK : r ≤ K) (htail : tail.length = K)
    (hprev : ∀ j' : List Bool, j'.length = 4 * N →
      BitString.binaryValue j' < BitString.binaryValue j →
      evalDesc C N D₁ j' = evalDesc C N D₂ j') (b : Bool) :
    let jb := head ++ (List.replicate (K - (r - 1)) false ++ List.replicate (r - 1) true) ++
      tail.take (K - r) ++ [b] ++ List.replicate (r - 1) false
    evalDesc C N D₁ jb = evalDesc C N D₂ jb := by
  intro jb
  have htail1 : (tail.take (K - r) ++ [b] ++ List.replicate (r - 1) false).length = K := by grind
  have hlen_j : head.length + K + K = 4 * N := by
    have hlj := congrArg List.length hsplit
    grind
  refine hprev jb (by grind) ?_
  rw [hsplit, hu_eq]
  simpa only [jb, List.append_assoc] using
    binaryValue_unary_step_lt (K := K) (r := r) (head := head)
      (tail₁ := tail.take (K - r) ++ [b] ++ List.replicate (r - 1) false) (tail₂ := tail)
      hr1 hrK (htail1.trans htail.symm)

private theorem leafBit1_hist (C : List Bool → List Bool) (N : ℕ) :
    ∀ (j : List Bool) (D₁ D₂ : HistreeDesc),
      j.length = 4 * N →
      (∀ j' : List Bool, j'.length = 4 * N → BitString.binaryValue j' < BitString.binaryValue j →
        evalDesc C N D₁ j' = evalDesc C N D₂ j') →
      leafBit1 C N j D₁ = leafBit1 C N j D₂ := by
  intro j D₁ D₂ hj hprev
  unfold leafBit1
  cases hv : validLeaf1 N j
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set u := (j.drop (2 * N)).take N
    set r := u.count true
    by_cases hr0 : r = 0
    · simp [hr0]
    · simp only [beq_eq_false_iff_ne.2 hr0, Bool.false_eq_true, ↓reduceIte]
      simp only [validLeaf1, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hsplit : j = j.take (2 * N) ++ u ++ j.drop (3 * N) := by
        rw [List.append_assoc, show j.drop (3 * N) = (j.drop (2 * N)).drop N by
          rw [List.drop_drop, show 2 * N + N = 3 * N by omega],
          List.take_append_drop, List.take_append_drop]
      have hc := evalDesc_unary_child_eq (K := N) (r := r) hj hsplit hv.1.2 (by omega)
        ((show u.length = N by grind) ▸ List.count_le_length) (by grind) hprev
      rw [hc false, hc true]

private theorem leafBit2_hist (C : List Bool → List Bool) (N : ℕ) (r₁ : List Bool) :
    ∀ (j : List Bool) (D₁ D₂ : HistreeDesc),
      j.length = 4 * N →
      (∀ j' : List Bool, j'.length = 4 * N → BitString.binaryValue j' < BitString.binaryValue j →
        evalDesc C N D₁ j' = evalDesc C N D₂ j') →
      leafBit2 C N r₁ j D₁ = leafBit2 C N r₁ j D₂ := by
  intro j D₁ D₂ hj hprev
  unfold leafBit2
  cases hv : validLeaf2 N j
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set u := j.take (2 * N)
    set r := u.count true
    by_cases hr0 : r = 0
    · simp [hr0]
    · simp only [beq_eq_false_iff_ne.2 hr0, Bool.false_eq_true, ↓reduceIte]
      simp only [validLeaf2, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hc := evalDesc_unary_child_eq (K := 2 * N) (r := r) (head := []) (tail := j.drop (2 * N))
        hj (by simpa only [List.nil_append] using (List.take_append_drop (2 * N) j).symm)
        hv.1.2 (by omega) ((show u.length = 2 * N by grind) ▸ List.count_le_length) (by grind) hprev
      dsimp only [List.nil_append] at hc
      rw [hc false, hc true]

/-- Equivalence splitting `BitString (avoidWitnessLen N)` into two `descBitLen N (4 * N)` halves. -/
private def splitAvoidWitness (N : ℕ) :
    BitString (avoidWitnessLen N) ≃
      BitString (descBitLen N (4 * N)) × BitString (descBitLen N (4 * N)) where
  toFun w :=
    (BitString.ofList (descBitLen N (4 * N)) ((List.ofFn w).take (descBitLen N (4 * N))),
     BitString.ofList (descBitLen N (4 * N)) ((List.ofFn w).drop (descBitLen N (4 * N))))
  invFun p := BitString.ofList (avoidWitnessLen N) (List.ofFn p.1 ++ List.ofFn p.2)
  left_inv w := by
    dsimp only
    rw [BitString.ofFn_ofList (by grind [avoidWitnessLen]),
      BitString.ofFn_ofList (by grind [avoidWitnessLen]),
      List.take_append_drop, BitString.ofList_ofFn]
  right_inv p := by
    dsimp only
    rw [BitString.ofFn_ofList (by grind [avoidWitnessLen]), List.take_left' List.length_ofFn,
      List.drop_left' List.length_ofFn, BitString.ofList_ofFn, BitString.ofList_ofFn]

private theorem ofFn_splitAvoidWitness {N : ℕ} (w : BitString (avoidWitnessLen N)) :
    List.ofFn (splitAvoidWitness N w).1 = (List.ofFn w).take (descBitLen N (4 * N)) ∧
    List.ofFn (splitAvoidWitness N w).2 = (List.ofFn w).drop (descBitLen N (4 * N)) :=
  ⟨BitString.ofFn_ofList (by grind [avoidWitnessLen]),
    BitString.ofFn_ofList (by grind [avoidWitnessLen])⟩

private theorem twoTreeOrderLt_eq_split (C : List Bool → List Bool) {N : ℕ}
    (w₁ w₂ : BitString (avoidWitnessLen N)) :
    twoTreeOrderLt C N (List.ofFn w₁) (List.ofFn w₂) =
      (histreeBitsLt C N (4 * N) (leafBit1 C N) (List.ofFn (splitAvoidWitness N w₁).1)
          (List.ofFn (splitAvoidWitness N w₂).1) ||
        (decide ((splitAvoidWitness N w₁).1 = (splitAvoidWitness N w₂).1) &&
          histreeBitsLt C N (4 * N)
            (leafBit2 C N (decodeDesc N (4 * N) (List.ofFn (splitAvoidWitness N w₁).1)).rootSeed)
            (List.ofFn (splitAvoidWitness N w₁).2) (List.ofFn (splitAvoidWitness N w₂).2))) := by
  have h1 := ofFn_splitAvoidWitness w₁
  have h2 := ofFn_splitAvoidWitness w₂
  simp only [twoTreeOrderLt, ← h1.1, ← h2.1, ← h1.2, ← h2.2,
    decide_eq_decide.2 List.ofFn_injective.eq_iff]

/-- **`twoTreeOrderLt` is a strict linear order** on `BitString (avoidWitnessLen N)` for every
map `C` and width `N`. -/
theorem isStrictLinearOrder_twoTreeOrderLt (C : List Bool → List Bool) (N : ℕ) :
    IsStrictLinearOrder (fun w₁ w₂ : BitString (avoidWitnessLen N) =>
      twoTreeOrderLt C N (List.ofFn w₁) (List.ofFn w₂)) := by
  have hprod := isStrictLinearOrder_lexProduct
    (isStrictLinearOrder_histreeBitsLt (leafBit1_hist C N))
    fun a : BitString (descBitLen N (4 * N)) =>
      isStrictLinearOrder_histreeBitsLt
        (leafBit2_hist C N (decodeDesc N (4 * N) (List.ofFn a)).rootSeed)
  exact ⟨fun w => (twoTreeOrderLt_eq_split C w w).trans (hprod.irrefl _),
    fun w₁ w₂ w₃ h12 h23 => (twoTreeOrderLt_eq_split C w₁ w₃).trans
      (hprod.trans ((twoTreeOrderLt_eq_split C w₁ w₂).symm.trans h12)
        ((twoTreeOrderLt_eq_split C w₂ w₃).symm.trans h23)),
    fun w₁ w₂ hne => by
      simpa only [twoTreeOrderLt_eq_split] using
        hprod.total fun h => hne ((splitAvoidWitness N).injective h)⟩

/-- **Master two-tree linear-order Range-Avoidance specification** [KortenPitassi2024]:
at the unique minimum `w*` of `twoTreeOrderLt C N` on `BitString (avoidWitnessLen N)` (`1 ≤ N`),
`twoTreeExtract C N (List.ofFn w*)` has length `2 * N` and lies outside the range of `C`. -/
theorem twoTreeExtract_min_spec {C : List Bool → List Bool} {N : ℕ} (hN : 1 ≤ N)
    (hC : ∀ x, x.length = N → (C x).length = 2 * N)
    {wstar : BitString (avoidWitnessLen N)}
    (hmin : ∀ w' : BitString (avoidWitnessLen N),
      twoTreeOrderLt C N (List.ofFn w') (List.ofFn wstar) = false) :
    (twoTreeExtract C N (List.ofFn wstar)).length = 2 * N ∧
      ∀ x : List Bool, x.length = N → C x ≠ twoTreeExtract C N (List.ofFn wstar) := by
  obtain ⟨hmin1, hmin2⟩ := lexProduct_min_spec
    (ltA := fun x y : BitString (descBitLen N (4 * N)) =>
      histreeBitsLt C N (4 * N) (leafBit1 C N) (List.ofFn x) (List.ofFn y))
    (ltB := fun a x y : BitString (descBitLen N (4 * N)) =>
      histreeBitsLt C N (4 * N) (leafBit2 C N (decodeDesc N (4 * N) (List.ofFn a)).rootSeed)
        (List.ofFn x) (List.ofFn y))
    fun q => by
      simpa only [twoTreeOrderLt_eq_split, (splitAvoidWitness N).apply_symm_apply] using
        hmin ((splitAvoidWitness N).symm q)
  obtain ⟨hwf1, hD1_min⟩ := decodeDesc_min_histreeBitsLt hmin1
  obtain ⟨hwf2, hD2_min⟩ := decodeDesc_min_histreeBitsLt hmin2
  set D₁ := decodeDesc N (4 * N) (List.ofFn (splitAvoidWitness N wstar).1)
  set D₂ := decodeDesc N (4 * N) (List.ofFn (splitAvoidWitness N wstar).2)
  unfold twoTreeExtract
  dsimp only
  rw [← (ofFn_splitAvoidWitness wstar).1, ← (ofFn_splitAvoidWitness wstar).2]
  cases hf1 : D₁.isFailed
  · cases hf2 : D₂.isFailed
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hleaf_ind {D : HistreeDesc} (hf : D.isFailed = false)
          {val target : List Bool → Bool} {lb : List Bool → HistreeDesc → Bool}
          (heval : ∀ j, j.length = 4 * N →
            ggmEval C N D.rootSeed j = (lb j D :: List.replicate (N - 1) false).take N)
          (hstep : ∀ j, j.length = 4 * N →
            (∀ j', j'.length = 4 * N → val j' = true →
              BitString.binaryValue j' < BitString.binaryValue j →
              ((evalDesc C N D j').getD []).getD 0 false = target j') →
            lb j D = if val j then target j else false) :
          ∀ j, j.length = 4 * N → val j = true →
            (ggmEval C N D.rootSeed j).getD 0 false = target j :=
        fun j => Nat.strong_induction_on
          (motive := fun v => ∀ j, BitString.binaryValue j = v → j.length = 4 * N →
            val j = true → (ggmEval C N D.rootSeed j).getD 0 false = target j)
          (BitString.binaryValue j) (fun _ ih j hbv hj hval => by
            rw [heval j hj, List.take_of_length_le (by grind), List.getD_cons_zero,
              hstep j hj fun j' hj' hv' hlt' => by
                rw [evalDesc_of_isFailed_false hf, Option.getD_some]
                exact ih _ (hbv ▸ hlt') j' rfl hj' hv']
            simp [hval]) j rfl
      have h1_leaf := hleaf_ind hf1
        (histreeDescLt_min_inRange_eval (by omega : 1 ≤ 4 * N) (leafBit1_hist C N) hwf1 hD1_min hf1)
        fun _ hj h => leafBit1_eq hC hj h
      have h2_leaf := hleaf_ind hf2
        (histreeDescLt_min_inRange_eval (by omega : 1 ≤ 4 * N) (leafBit2_hist C N D₁.rootSeed)
          hwf2 hD2_min hf2)
        fun _ hj h => leafBit2_eq D₁.rootSeed hj h
      exact lexFirstNonImage_spec_of_validLeaf2 hN hC
        (fun _ hy => inRangeViaG1_iff_of_validLeaf1 hC h1_leaf hy) h2_leaf
    · simpa only [Bool.false_eq_true, ↓reduceIte] using
        histreeDescLt_min_failed_not_in_range hC (leafBit2_hist C N D₁.rootSeed) hwf2 hD2_min hf2
  · simpa only [↓reduceIte] using
      histreeDescLt_min_failed_not_in_range hC (leafBit1_hist C N) hwf1 hD1_min hf1

/-! ### 5. Polynomial-time computability of `twoTreeOrderLt` and `twoTreeExtract` -/

@[local fun_prop]
private theorem computableInPolyTime_leafRankLt {γ : Type} {encIn : γ ↪ List Bool}
    {N : γ → ℕ} {tb : γ → Bool} {a₁ a₂ : γ → List Bool}
    (hN : ComputableInPolyTime N encIn encUnary)
    (htb : ComputableInPolyTime tb encIn encBool)
    (ha₁ : ComputableInPolyTime a₁ encIn encBits)
    (ha₂ : ComputableInPolyTime a₂ encIn encBits) :
    ComputableInPolyTime (fun a => leafRankLt (N a) (tb a) (a₁ a) (a₂ a)) encIn encBool := by
  polytime [leafRankLt]

private theorem computableInPolyTime_histreeBitsLt {γ π : Type} {encIn : γ ↪ List Bool}
    {encP : π ↪ List Bool} {par : γ → π} {N d : γ → ℕ} {w₁ w₂ : γ → List Bool}
    {C : π → List Bool → List Bool}
    {leafBit : γ → List Bool → HistreeDesc → Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hw₁ : ComputableInPolyTime w₁ encIn encBits)
    (hw₂ : ComputableInPolyTime w₂ encIn encBits)
    (hC : ComputableInPolyTime (fun p : π × List Bool => C p.1 p.2)
      (encProd encP encBits) encBits)
    (hleaf : ComputableInPolyTime (fun p : γ × (List Bool × HistreeDesc) =>
      leafBit p.1 p.2.1 p.2.2) (encProd encIn (encProd encBits encHistreeDesc)) encBool) :
    ComputableInPolyTime
      (fun a => histreeBitsLt (C (par a)) (N a) (d a) (leafBit a) (w₁ a) (w₂ a))
      encIn encBool := by
  have hDe : ComputableInPolyTime (fun a =>
      if descStopLt (decodeDesc (N a) (d a) (w₂ a)) (decodeDesc (N a) (d a) (w₁ a)) then
        decodeDesc (N a) (d a) (w₂ a)
      else decodeDesc (N a) (d a) (w₁ a)) encIn encHistreeDesc := by polytime
  have hDl : ComputableInPolyTime (fun a =>
      if descStopLt (decodeDesc (N a) (d a) (w₂ a)) (decodeDesc (N a) (d a) (w₁ a)) then
        decodeDesc (N a) (d a) (w₁ a)
      else decodeDesc (N a) (d a) (w₂ a)) encIn encHistreeDesc := by polytime
  have hdiff := computableInPolyTime_findFirstDiff hpar hN hDe hDl hC
  have hfinal := computableInPolyTime_descentIterate hpar hN hd hdiff hC
  have hlb := hleaf.comp (g := fun a => (a,
    (((descentStep (C (par a)) (N a) (d a))^[d a]
      ⟨false, false, (findFirstDiff (C (par a)) (N a) _ _).rp,
        (findFirstDiff (C (par a)) (N a) _ _).ae,
        (findFirstDiff (C (par a)) (N a) _ _).al⟩).cur,
      if descStopLt (decodeDesc (N a) (d a) (w₂ a)) (decodeDesc (N a) (d a) (w₁ a)) then
        decodeDesc (N a) (d a) (w₂ a)
      else decodeDesc (N a) (d a) (w₁ a)))) (by fun_prop)
  polytime [histreeBitsLt, histreeDescLt]

/-- **Polynomial-time computability of `twoTreeOrderLt`**, parametric in any polynomial-time
map `C : π → List Bool → List Bool`. -/
theorem computableInPolyTime_twoTreeOrderLt {γ π : Type} {encIn : γ ↪ List Bool}
    {encP : π ↪ List Bool} {par : γ → π} {N : γ → ℕ} {w₁ w₂ : γ → List Bool}
    {C : π → List Bool → List Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hw₁ : ComputableInPolyTime w₁ encIn encBits)
    (hw₂ : ComputableInPolyTime w₂ encIn encBits)
    (hC : ComputableInPolyTime (fun p : π × List Bool => C p.1 p.2)
      (encProd encP encBits) encBits) :
    ComputableInPolyTime (fun a => twoTreeOrderLt (C (par a)) (N a) (w₁ a) (w₂ a))
      encIn encBool := by
  have h1 := computableInPolyTime_histreeBitsLt hpar hN (d := fun a => 4 * N a)
    (w₁ := fun a => (w₁ a).take (descBitLen (N a) (4 * N a)))
    (w₂ := fun a => (w₂ a).take (descBitLen (N a) (4 * N a)))
    (leafBit := fun a => leafBit1 (C (par a)) (N a))
    (by fun_prop) (by fun_prop) (by fun_prop) hC
    (computableInPolyTime_leafBit1 (encIn := encProd encIn (encProd encBits encHistreeDesc))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hC)
  have h2 := computableInPolyTime_histreeBitsLt hpar hN (d := fun a => 4 * N a)
    (w₁ := fun a => (w₁ a).drop (descBitLen (N a) (4 * N a)))
    (w₂ := fun a => (w₂ a).drop (descBitLen (N a) (4 * N a)))
    (leafBit := fun a => leafBit2 (C (par a)) (N a)
      (decodeDesc (N a) (4 * N a) ((w₁ a).take (descBitLen (N a) (4 * N a)))).rootSeed)
    (by fun_prop) (by fun_prop) (by fun_prop) hC
    (computableInPolyTime_leafBit2 (encIn := encProd encIn (encProd encBits encHistreeDesc))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hC)
  polytime [twoTreeOrderLt]

/-- **Polynomial-time computability of `twoTreeExtract`**, parametric in any polynomial-time
map `C : π → List Bool → List Bool`. -/
theorem computableInPolyTime_twoTreeExtract {γ π : Type} {encIn : γ ↪ List Bool}
    {encP : π ↪ List Bool} {par : γ → π} {N : γ → ℕ} {w : γ → List Bool}
    {C : π → List Bool → List Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits)
    (hC : ComputableInPolyTime (fun p : π × List Bool => C p.1 p.2)
      (encProd encP encBits) encBits) :
    ComputableInPolyTime (fun a => twoTreeExtract (C (par a)) (N a) (w a)) encIn encBits := by
  have hlex := computableInPolyTime_lexFirstNonImage hpar hN
    (by fun_prop : ComputableInPolyTime
      (fun a => (decodeDesc (N a) (4 * N a) ((w a).drop (descBitLen (N a) (4 * N a)))).rootSeed)
      encIn encBits) hC
  polytime [twoTreeExtract]

end Cslib.Complexity
