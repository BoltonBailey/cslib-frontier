/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Market.Basic
public import CslibFrontier.Algorithms.Lean.MaxFlow.RealFlow
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spending-constraint utilities and piecewise-linear concave Fisher markets

This module formalizes Exercises 5.3, 5.4, and 5.5 of [Vazirani2007] (Chapter 5, pp. 133–134)
on spending-constraint utility functions in Fisher's market model and their fixed-point relation to
separable piecewise-linear concave (PLC) Fisher markets:

1. **Spending-constraint Fisher markets (`SpendingConstraintMarket`, Exercise 5.3, p. 133):**
   Each buyer `i : I` has budget `budget i ≥ 0` and, for each good `g : G`, a finite list of
   budget segments (`SpendingSegment`, with marginal utility rate `rate ≥ 0` per unit of good `g`
   and maximum spendable budget `cap ≥ 0`, representing a nonincreasing step rate function
   `r_{i g} : [0, e_i] → ℝ_+`). At positive prices `p : G → ℝ`, spending `s` on a segment yields
   utility `(rate / p g) * s`.
   * **Exercise 5.3(a) (Optimal bundle algorithm):** `optimalSpending` sorts buyer `i`'s segments
     in decreasing order of bang-per-buck `rate / p g` and greedily allocates `budget i` down the
     list. We prove optimality (`optimalSpending_spec`) and the exact marginal bang-per-buck
     threshold characterization (`isOptimalSpending_iff_exists_threshold`).
   * **Exercise 5.3(b)–(c) (Equilibrium test and allocation via max-flow):** using each buyer's
     unique optimal marginal bang-per-buck `marginalBangPerBuck`, forced spending (`rate / p g > α`)
     is deducted from budgets and good revenues, and equality segments (`rate / p g = α`) populate
     the bipartite network `spendingFlowNetwork`. We prove that `p > 0` is an equilibrium price
     vector if and only if forced spending does not exceed good revenues, aggregate revenue equals
     aggregate budget, and the maximum `s`–`t` flow in `spendingFlowNetwork` saturates all
     remaining budgets (`exists_isEquilibrium_iff_isMaxRealFlow`), and explicitly construct an
     equilibrium segment allocation from any maximum flow (`allocationOfFlow_isEquilibrium`).

2. **Uniqueness of equilibrium prices (Exercise 5.4, p. 133):**
   `price_eq_of_isEquilibrium` proves that whenever every good has positive supply and every
   buyer's budget can be absorbed by positive-rate segments (`budget i ≤ ∑_{rate > 0} cap`),
   equilibrium prices of a `SpendingConstraintMarket` are unique.

3. **Fixed-point characterization of PLC Fisher equilibria (Exercise 5.5, pp. 133–134):**
   A `PLCFisherMarket` specifies separable piecewise-linear concave utilities via quantity-capped
   segments (`PLCSegment`: marginal utility `rate ≥ 0`, quantity capacity `qtyCap ≥ 0`). Given
   positive prices `p`, `PLCFisherMarket.toSpendingConstraint p` sets each segment's spending cap
   to `p g * qtyCap` (corresponding to `h_{i g}(y) = g_{i g}(y / p_g)`; note the printed typo
   `p_{ij}` for `p_j` on p. 133). We prove `isEquilibriumPrice_iff_spendingFixedPoint` and
   `isEquilibriumPrice_iff_eq_spendingEquilibrium`: `p` is an equilibrium price vector of the PLC
   market if and only if `p` is a fixed point (`p = p'`) of the spending-constraint equilibrium
   price map.

## Main definitions

* `Cslib.GameTheory.Market.SpendingSegment`,
  `Cslib.GameTheory.Market.SpendingConstraintMarket`: spending-constraint Fisher market model.
* `Cslib.GameTheory.Market.SpendingConstraintMarket.optimalSpending`,
  `Cslib.GameTheory.Market.SpendingConstraintMarket.marginalBangPerBuck`: greedy optimal bundle
  algorithm and optimal marginal bang-per-buck threshold (Exercise 5.3(a)).
* `Cslib.GameTheory.Market.SpendingConstraintMarket.SpendingFlowVertex`,
  `Cslib.GameTheory.Market.SpendingConstraintMarket.spendingFlowNetwork`,
  `Cslib.GameTheory.Market.SpendingConstraintMarket.allocationOfFlow`: bipartite equality-segment
  flow network and flow-to-allocation map (Exercise 5.3(b)–(c)).
* `Cslib.GameTheory.Market.PLCSegment`,
  `Cslib.GameTheory.Market.PLCFisherMarket`,
  `Cslib.GameTheory.Market.PLCFisherMarket.toSpendingConstraint`: separable piecewise-linear
  concave Fisher market and its price-indexed spending-constraint market (Exercise 5.5).

## Main results

* `Cslib.GameTheory.Market.SpendingConstraintMarket.optimalSpending_spec`,
  `Cslib.GameTheory.Market.SpendingConstraintMarket.isOptimalSpending_iff_exists_threshold`:
  correctness of the greedy optimal-bundle algorithm and threshold characterization
  (Exercise 5.3(a)).
* `Cslib.GameTheory.Market.SpendingConstraintMarket.exists_isEquilibrium_iff_isMaxRealFlow`,
  `Cslib.GameTheory.Market.SpendingConstraintMarket.allocationOfFlow_isEquilibrium`: max-flow
  characterization of equilibrium prices and allocation construction (Exercise 5.3(b)–(c)).
* `Cslib.GameTheory.Market.SpendingConstraintMarket.price_eq_of_isEquilibrium`: uniqueness of
  spending-constraint equilibrium prices (Exercise 5.4).
* `Cslib.GameTheory.Market.PLCFisherMarket.isEquilibriumPrice_iff_spendingFixedPoint`,
  `Cslib.GameTheory.Market.PLCFisherMarket.isEquilibriumPrice_iff_eq_spendingEquilibrium`:
  fixed-point characterization of PLC Fisher equilibrium prices (Exercise 5.5).

## References

* [Vazirani2007]
-/

public section

namespace Cslib.GameTheory.Market

open Finset Cslib.Algorithms.Lean.MaxFlow Cslib.WeightedCut

/-! ### Exercise 5.3: Spending-constraint Fisher markets -/

/-- A constant-rate budget segment of a spending-constraint utility function ([Vazirani2007],
Exercise 5.3, p. 133): spending up to `cap` dollars on this segment yields utility at rate `rate`
per unit of good received (i.e., `rate / p_g` utility per dollar spent at price `p_g`). -/
structure SpendingSegment where
  /-- Marginal utility derived per unit of good received on this segment. -/
  rate : ℝ
  /-- Maximum budget spendable on this segment. -/
  cap : ℝ
  /-- Marginal utility rate is nonnegative. -/
  rate_nonneg : 0 ≤ rate
  /-- Spending capacity is nonnegative. -/
  cap_nonneg : 0 ≤ cap

/-- A **spending-constraint Fisher market** ([Vazirani2007], Exercise 5.3, p. 133): buyers `I` have
budgets `budget i ≥ 0`, goods `G` have supplies `supply g ≥ 0`, and each pair `(i, g)` has a finite
list of budget segments `segments i g` (representing a decreasing step rate function `r_{i g}`). -/
structure SpendingConstraintMarket (I G : Type*) where
  /-- Exogenous money budget `budget i` of buyer `i`. -/
  budget : I → ℝ
  /-- Available supply `supply g` of good `g`. -/
  supply : G → ℝ
  /-- Budget segments of buyer `i` for good `g`. -/
  segments : I → G → List SpendingSegment
  /-- Buyer budgets are nonnegative. -/
  budget_nonneg : ∀ i : I, 0 ≤ budget i
  /-- Good supplies are nonnegative. -/
  supply_nonneg : ∀ g : G, 0 ≤ supply g

namespace SpendingConstraintMarket

section Basic

variable {I G : Type*} (M : SpendingConstraintMarket I G)

/-- A segment index `(g, k)` for buyer `i`: good `g` paired with a valid index `k` into
`M.segments i g`. -/
abbrev Seg (i : I) := Σ g : G, Fin (M.segments i g).length

/-- The `SpendingSegment` at index `seg` for buyer `i`. -/
def segAt (i : I) (seg : M.Seg i) : SpendingSegment :=
  (M.segments i seg.fst)[seg.snd]

/-- Utility rate of segment `seg` for buyer `i`. -/
def segRate (i : I) (seg : M.Seg i) : ℝ :=
  (M.segAt i seg).rate

theorem segRate_eq (i : I) (seg : M.Seg i) :
    M.segRate i seg = (M.segments i seg.fst)[seg.snd].rate := by rfl

/-- Spending capacity of segment `seg` for buyer `i`. -/
def segCap (i : I) (seg : M.Seg i) : ℝ :=
  (M.segAt i seg).cap

theorem segCap_eq (i : I) (seg : M.Seg i) :
    M.segCap i seg = (M.segments i seg.fst)[seg.snd].cap := by rfl

theorem segRate_nonneg (i : I) (seg : M.Seg i) : 0 ≤ M.segRate i seg :=
  (M.segAt i seg).rate_nonneg

theorem segCap_nonneg (i : I) (seg : M.Seg i) : 0 ≤ M.segCap i seg :=
  (M.segAt i seg).cap_nonneg

/-- Bang-per-buck `rate / p g` of segment `seg` for buyer `i` at prices `p`. -/
noncomputable def segBpb (p : G → ℝ) (i : I) (seg : M.Seg i) : ℝ :=
  M.segRate i seg / p seg.fst

theorem segBpb_eq (p : G → ℝ) (i : I) (seg : M.Seg i) :
    M.segBpb p i seg = M.segRate i seg / p seg.fst := by rfl

theorem segBpb_nonneg {p : G → ℝ} (hp : ∀ g, 0 ≤ p g) (i : I) (seg : M.Seg i) :
    0 ≤ M.segBpb p i seg :=
  div_nonneg (M.segRate_nonneg i seg) (hp seg.fst)

variable [Fintype G]

/-- A segment spending vector `s : M.Seg i → ℝ` is **budget-feasible** for buyer `i` if every
segment's spending lies in `[0, segCap]` and total spending is at most `M.budget i`. -/
@[expose] def IsFeasibleSpending (i : I) (s : M.Seg i → ℝ) : Prop :=
  (∀ seg, 0 ≤ s seg ∧ s seg ≤ M.segCap i seg) ∧ ∑ seg : M.Seg i, s seg ≤ M.budget i

/-- Utility obtained by buyer `i` from segment spending `s` at prices `p`. -/
noncomputable def spendingUtility (p : G → ℝ) (i : I) (s : M.Seg i → ℝ) : ℝ :=
  ∑ seg : M.Seg i, M.segBpb p i seg * s seg

/-- Segment spending `s` is **optimal** for buyer `i` at prices `p` if it is budget-feasible and
maximizes `spendingUtility p i` over all budget-feasible segment spendings. -/
@[expose] def IsOptimalSpending (p : G → ℝ) (i : I) (s : M.Seg i → ℝ) : Prop :=
  M.IsFeasibleSpending i s ∧
    ∀ s', M.IsFeasibleSpending i s' → M.spendingUtility p i s' ≤ M.spendingUtility p i s

/-- Total money spent by buyer `i` on good `g` under segment spending `s`. -/
def goodSpend (i : I) (s : M.Seg i → ℝ) (g : G) : ℝ :=
  ∑ k : Fin (M.segments i g).length, s ⟨g, k⟩

omit [Fintype G] in
theorem goodSpend_eq (i : I) (s : M.Seg i → ℝ) (g : G) :
    M.goodSpend i s g = ∑ k : Fin (M.segments i g).length, s ⟨g, k⟩ := by rfl

theorem sum_goodSpend_eq_sum (i : I) (s : M.Seg i → ℝ) :
    ∑ g : G, M.goodSpend i s g = ∑ seg : M.Seg i, s seg := by
  rw [Fintype.sum_sigma]
  rfl

/-- Total positive-rate segment capacity available to buyer `i`. -/
noncomputable def posRateCapSum (i : I) : ℝ :=
  open scoped Classical in
  ∑ seg : M.Seg i, if 0 < M.segRate i seg then M.segCap i seg else 0

theorem posRateCapSum_eq (i : I) :
    M.posRateCapSum i =
      open scoped Classical in
      ∑ seg : M.Seg i, if 0 < M.segRate i seg then M.segCap i seg else 0 := by rfl

/-- Total segment capacity available to buyer `i`. -/
def totalCapSum (i : I) : ℝ :=
  ∑ seg : M.Seg i, M.segCap i seg

theorem posRateCapSum_le_totalCapSum (i : I) : M.posRateCapSum i ≤ M.totalCapSum i := by
  classical
  refine Finset.sum_le_sum fun seg _ => ?_
  split_ifs
  · exact le_rfl
  · exact M.segCap_nonneg i seg

/-- A **spending-constraint market equilibrium** ([Vazirani2007], Exercise 5.3, p. 133): strictly
positive prices `p` and segment spendings `s i` for every buyer `i` such that each buyer chooses an
optimal segment spending, every buyer exhausts her budget, and total spending on every good `g`
equals `p g * M.supply g` (so total allocated quantity `(∑ i, goodSpend i (s i) g) / p g` equals
`M.supply g`). -/
@[expose] def IsEquilibrium [Fintype I] (s : ∀ i : I, M.Seg i → ℝ) (p : G → ℝ) : Prop :=
  (∀ g, 0 < p g) ∧
    (∀ i, M.IsOptimalSpending p i (s i)) ∧
    (∀ i, ∑ seg : M.Seg i, s i seg = M.budget i) ∧
    (∀ g, ∑ i : I, M.goodSpend i (s i) g = p g * M.supply g)

theorem IsEquilibrium.sum_price_mul_supply [Fintype I] {M : SpendingConstraintMarket I G}
    {s : ∀ i : I, M.Seg i → ℝ} {p : G → ℝ} (heq : M.IsEquilibrium s p) :
    ∑ g : G, p g * M.supply g = ∑ i : I, M.budget i := by
  calc ∑ g : G, p g * M.supply g
      = ∑ g : G, ∑ i : I, M.goodSpend i (s i) g :=
          Finset.sum_congr rfl fun g _ => (heq.2.2.2 g).symm
    _ = ∑ i : I, ∑ g : G, M.goodSpend i (s i) g := Finset.sum_comm
    _ = ∑ i : I, ∑ seg : M.Seg i, s i seg :=
          Finset.sum_congr rfl fun i _ => M.sum_goodSpend_eq_sum i (s i)
    _ = ∑ i : I, M.budget i :=
          Finset.sum_congr rfl fun i _ => heq.2.2.1 i

/-! ### Exercise 5.3(a): Threshold characterization and greedy optimal-bundle algorithm -/

/-- Threshold optimality condition: every segment strictly above `α` is saturated (`s = cap`),
every segment strictly below `α` receives `0`, and if `α > 0` the budget is exhausted. -/
@[expose] def IsThresholdSpending (p : G → ℝ) (i : I) (α : ℝ) (s : M.Seg i → ℝ) : Prop :=
  M.IsFeasibleSpending i s ∧
    0 ≤ α ∧
    (∀ seg, α < M.segBpb p i seg → s seg = M.segCap i seg) ∧
    (∀ seg, M.segBpb p i seg < α → s seg = 0) ∧
    (0 < α → ∑ seg : M.Seg i, s seg = M.budget i)

/-- Algebraic decomposition of the utility gap `U(s) - U(s')` relative to a threshold `α`, together
with nonnegativity of each summand whenever `s` satisfies `IsThresholdSpending p i α s` and `s'` is
budget-feasible. -/
private theorem spendingUtility_sub_decomp {M : SpendingConstraintMarket I G}
    {p : G → ℝ} {i : I} {α : ℝ} {s s' : M.Seg i → ℝ}
    (ht : M.IsThresholdSpending p i α s) (hs' : M.IsFeasibleSpending i s') :
    M.spendingUtility p i s - M.spendingUtility p i s' =
      (∑ seg : M.Seg i, (M.segBpb p i seg - α) * (s seg - s' seg)) +
        α * ((∑ seg : M.Seg i, s seg) - ∑ seg : M.Seg i, s' seg) ∧
    (∀ seg : M.Seg i, 0 ≤ (M.segBpb p i seg - α) * (s seg - s' seg)) ∧
    0 ≤ α * ((∑ seg : M.Seg i, s seg) - ∑ seg : M.Seg i, s' seg) := by
  refine ⟨?_, fun seg => ?_, ?_⟩
  · simp only [spendingUtility, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  · rcases lt_trichotomy (M.segBpb p i seg) α with hlt | heq | hgt
    · rw [ht.2.2.2.1 seg hlt]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [(hs'.1 seg).1])
    · rw [heq, sub_self, zero_mul]
    · rw [ht.2.2.1 seg hgt]
      exact mul_nonneg (by linarith) (by linarith [(hs'.1 seg).2])
  · rcases ht.2.1.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    · rw [ht.2.2.2.2 hpos]
      exact mul_nonneg hpos.le (sub_nonneg.2 hs'.2)

/-- Every threshold spending is optimal for buyer `i` at prices `p`. -/
theorem IsThresholdSpending.isOptimalSpending {M : SpendingConstraintMarket I G}
    {p : G → ℝ} {i : I} {α : ℝ} {s : M.Seg i → ℝ}
    (ht : M.IsThresholdSpending p i α s) :
    M.IsOptimalSpending p i s := by
  refine ⟨ht.1, fun s' hs' => ?_⟩
  obtain ⟨hdiff, hterm_nn, h2⟩ := spendingUtility_sub_decomp ht hs'
  have h1 : 0 ≤ ∑ seg : M.Seg i, (M.segBpb p i seg - α) * (s seg - s' seg) :=
    Finset.sum_nonneg fun seg _ => hterm_nn seg
  linarith

private theorem list_sum_nonneg {α : Type*} (l : List α) (f : α → ℝ)
    (hf : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (hf a (List.mem_cons_self ..))
      (ih fun x hx => hf x (List.mem_cons_of_mem _ hx))

private theorem list_mem_le_sum {α : Type*} (l : List α) (f : α → ℝ)
    (hf : ∀ x ∈ l, 0 ≤ f x) {a : α} (ha : a ∈ l) : f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 ha with rfl | hxs
    · linarith [list_sum_nonneg xs f fun y hy => hf y (List.mem_cons_of_mem _ hy)]
    · linarith [hf x (List.mem_cons_self ..),
        ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) hxs]

/-- Greedy allocation along a list of segments `l` with remaining budget `rem`. -/
private noncomputable def greedyList (i : I) :
    List (M.Seg i) → ℝ → (M.Seg i → ℝ)
  | [], _ => fun _ => 0
  | seg :: rest, rem =>
      open scoped Classical in
      let alloc := min (M.segCap i seg) (max 0 rem)
      let tail := greedyList i rest (rem - alloc)
      fun seg' => if seg' = seg then alloc else tail seg'

omit [Fintype G] in
private theorem greedyList_spec (p : G → ℝ) (hp : ∀ g, 0 < p g) (i : I) :
    ∀ (l : List (M.Seg i)) (_hnodup : l.Nodup)
      (_hsorted : l.Pairwise (fun a b => M.segBpb p i b ≤ M.segBpb p i a))
      (rem : ℝ) (_hrem : 0 ≤ rem),
      let s := M.greedyList i l rem
      (∀ seg, 0 ≤ s seg ∧ s seg ≤ M.segCap i seg) ∧
      (∀ seg, seg ∉ l → s seg = 0) ∧
      ((l.map s).sum = min rem (l.map (M.segCap i)).sum) ∧
      ∃ α : ℝ, 0 ≤ α ∧
        (α = 0 ∨ ∃ b ∈ l, α = M.segBpb p i b) ∧
        (∀ seg ∈ l, α < M.segBpb p i seg → s seg = M.segCap i seg) ∧
        (∀ seg ∈ l, M.segBpb p i seg < α → s seg = 0) ∧
        (0 < α → rem ≤ (l.map (M.segCap i)).sum) := by
  classical
  intro l
  induction l with
  | nil =>
    intro _ _ rem hrem
    refine ⟨fun _ => ⟨le_rfl, M.segCap_nonneg i _⟩, fun _ _ => rfl, ?_, 0, le_rfl, Or.inl rfl,
      fun _ h => by simp at h, fun _ h => by simp at h, fun h => absurd h (lt_irrefl 0)⟩
    simp [greedyList, min_eq_right hrem]
  | cons seg rest ih =>
    intro hnodup hsorted rem hrem
    rw [List.nodup_cons] at hnodup
    rw [List.pairwise_cons] at hsorted
    obtain ⟨hseg_not_mem, hrest_nodup⟩ := hnodup
    obtain ⟨hseg_ge, hrest_sorted⟩ := hsorted
    set alloc := min (M.segCap i seg) (max 0 rem)
    have hmax : max 0 rem = rem := max_eq_right hrem
    have halloc_eq : alloc = min (M.segCap i seg) rem := by rw [← hmax]
    have halloc_nn : 0 ≤ alloc := by rw [halloc_eq]; exact le_min (M.segCap_nonneg i seg) hrem
    have halloc_cap : alloc ≤ M.segCap i seg := by rw [halloc_eq]; exact min_le_left _ _
    have halloc_rem : alloc ≤ rem := by rw [halloc_eq]; exact min_le_right _ _
    have hrem' : 0 ≤ rem - alloc := sub_nonneg.2 halloc_rem
    obtain ⟨hbnd_t, hout_t, hsum_t, α_t, hαt_nn, hαt_mem, hgt_t, hlt_t, hpos_t⟩ :=
      ih hrest_nodup hrest_sorted (rem - alloc) hrem'
    set tail := M.greedyList i rest (rem - alloc)
    have hs_apply : ∀ seg', M.greedyList i (seg :: rest) rem seg' =
        if seg' = seg then alloc else tail seg' := fun _ => rfl
    have hcap_nn : 0 ≤ (rest.map (M.segCap i)).sum :=
      list_sum_nonneg rest (M.segCap i) fun x _ => M.segCap_nonneg i x
    have hmap_rest : rest.map (M.greedyList i (seg :: rest) rem) = rest.map tail := by
      refine List.map_congr_left fun a ha => ?_
      have hne : a ≠ seg := fun h => hseg_not_mem (h ▸ ha)
      simp only [hs_apply a, hne, ↓reduceIte]
    have hsum_eq : ((seg :: rest).map (M.greedyList i (seg :: rest) rem)).sum =
        min rem ((seg :: rest).map (M.segCap i)).sum := by
      rw [List.map_cons, List.sum_cons, hmap_rest, List.map_cons, List.sum_cons]
      have hhd : M.greedyList i (seg :: rest) rem seg = alloc := by simp only [hs_apply, ↓reduceIte]
      rw [hhd, hsum_t]
      rcases le_total (M.segCap i seg) rem with hle | hle
      · have ha : alloc = M.segCap i seg := by rw [halloc_eq, min_eq_left hle]
        rw [ha]
        rcases le_total (rem - M.segCap i seg) (rest.map (M.segCap i)).sum with h2 | h2
        · rw [min_eq_left h2, min_eq_left (by linarith)]; ring
        · rw [min_eq_right h2, min_eq_right (by linarith)]
      · have ha : alloc = rem := by rw [halloc_eq, min_eq_right hle]
        rw [ha, sub_self, min_eq_left hcap_nn, add_zero, min_eq_left (by linarith)]
    refine ⟨fun seg' => ?_, fun seg' hmem => ?_, hsum_eq, ?_⟩
    · rw [hs_apply seg']
      by_cases h : seg' = seg
      · subst h; simp only [↓reduceIte]; exact ⟨halloc_nn, halloc_cap⟩
      · simp only [h, ↓reduceIte]; exact hbnd_t seg'
    · rw [hs_apply seg']
      have hne : seg' ≠ seg := fun h => hmem (h ▸ List.mem_cons_self ..)
      have hnr : seg' ∉ rest := fun h => hmem (List.mem_cons_of_mem _ h)
      simp [hne, hout_t seg' hnr]
    · by_cases hfull : M.segCap i seg ≤ rem
      · have ha : alloc = M.segCap i seg := by rw [halloc_eq, min_eq_left hfull]
        have hαt_le_seg : α_t ≤ M.segBpb p i seg := by
          rcases hαt_mem with rfl | ⟨b, hb, rfl⟩
          · exact M.segBpb_nonneg (fun g => (hp g).le) i seg
          · exact hseg_ge b hb
        have hαt_mem' : α_t = 0 ∨ ∃ b ∈ seg :: rest, α_t = M.segBpb p i b := by
          rcases hαt_mem with h0 | ⟨b, hb, hbeq⟩
          · exact Or.inl h0
          · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hbeq⟩
        refine ⟨α_t, hαt_nn, hαt_mem', fun seg' hmem hgt => ?_, fun seg' hmem hlt => ?_,
          fun hpos => ?_⟩
        · rcases List.mem_cons.1 hmem with rfl | hmr
          · simp only [hs_apply, ↓reduceIte, ha]
          · have hne : seg' ≠ seg := fun h => hseg_not_mem (h ▸ hmr)
            simp only [hs_apply, hne, ↓reduceIte]
            exact hgt_t seg' hmr hgt
        · rcases List.mem_cons.1 hmem with rfl | hmr
          · exact absurd hlt (not_lt_of_ge hαt_le_seg)
          · have hne : seg' ≠ seg := fun h => hseg_not_mem (h ▸ hmr)
            simp only [hs_apply, hne, ↓reduceIte]
            exact hlt_t seg' hmr hlt
        · have h := hpos_t hpos
          rw [ha] at h
          simp only [List.map_cons, List.sum_cons]; linarith
      · push Not at hfull
        have ha : alloc = rem := by rw [halloc_eq, min_eq_right hfull.le]
        have hrem0 : rem - alloc = 0 := by linarith
        have htail0 : ∀ seg', tail seg' = 0 := by
          intro seg'
          by_cases hm : seg' ∈ rest
          · have hsum0 : (rest.map tail).sum = 0 := by
              rw [hsum_t, hrem0, min_eq_left hcap_nn]
            have hle : tail seg' ≤ (rest.map tail).sum :=
              list_mem_le_sum rest tail (fun y _ => (hbnd_t y).1) hm
            exact le_antisymm (hle.trans hsum0.le) (hbnd_t seg').1
          · exact hout_t seg' hm
        refine ⟨M.segBpb p i seg, M.segBpb_nonneg (fun g => (hp g).le) i seg,
          Or.inr ⟨seg, List.mem_cons_self .., rfl⟩,
          fun seg' hmem hgt => ?_, fun seg' hmem hlt => ?_, fun _ => ?_⟩
        · exfalso
          rcases List.mem_cons.1 hmem with rfl | hmr
          · exact lt_irrefl _ hgt
          · exact not_lt_of_ge (hseg_ge seg' hmr) hgt
        · rcases List.mem_cons.1 hmem with rfl | hmr
          · exact absurd hlt (lt_irrefl _)
          · have hne : seg' ≠ seg := fun h => hseg_not_mem (h ▸ hmr)
            simp only [hs_apply, hne, ↓reduceIte, htail0 seg']
        · simp only [List.map_cons, List.sum_cons]
          linarith

/-- List of all segments of buyer `i` sorted in nonincreasing order of bang-per-buck at prices
`p`. -/
noncomputable def sortedSegments (p : G → ℝ) (i : I) : List (M.Seg i) :=
  open scoped Classical in
  ((Finset.univ : Finset (M.Seg i)).toList).mergeSort
    (fun a b => decide (M.segBpb p i b ≤ M.segBpb p i a))

/-- **Exercise 5.3(a) greedy optimal-bundle algorithm** ([Vazirani2007], p. 133): sort buyer `i`'s
segments in decreasing order of bang-per-buck `rate / p g` and greedily allocate `M.budget i`. -/
noncomputable def optimalSpending (p : G → ℝ) (i : I) : M.Seg i → ℝ :=
  M.greedyList i (M.sortedSegments p i) (M.budget i)

/-- **Exercise 5.3(a) correctness** ([Vazirani2007], p. 133): at any positive prices `p`,
`optimalSpending p i` satisfies the threshold optimality condition for some `α ≥ 0` and is an
optimal segment spending for buyer `i` (exhausting `M.budget i` whenever `M.budget i ≤
M.totalCapSum i`). -/
theorem optimalSpending_spec {p : G → ℝ} (hp : ∀ g, 0 < p g) (i : I) :
    (∃ α : ℝ, M.IsThresholdSpending p i α (M.optimalSpending p i)) ∧
      M.IsOptimalSpending p i (M.optimalSpending p i) ∧
      ∑ seg : M.Seg i, M.optimalSpending p i seg = min (M.budget i) (M.totalCapSum i) := by
  classical
  let l₀ := (Finset.univ : Finset (M.Seg i)).toList
  let r : M.Seg i → M.Seg i → Bool := fun a b => decide (M.segBpb p i b ≤ M.segBpb p i a)
  have hsorted_def : M.sortedSegments p i = l₀.mergeSort r := rfl
  have hperm : (M.sortedSegments p i).Perm l₀ := hsorted_def ▸ List.mergeSort_perm l₀ r
  have hnodup : (M.sortedSegments p i).Nodup := hperm.nodup_iff.2 (Finset.nodup_toList _)
  have hmem : ∀ seg : M.Seg i, seg ∈ M.sortedSegments p i := fun seg =>
    hperm.mem_iff.2 (Finset.mem_toList.2 (Finset.mem_univ seg))
  have hsorted : (M.sortedSegments p i).Pairwise (fun a b => M.segBpb p i b ≤ M.segBpb p i a) := by
    have hp' : (l₀.mergeSort r).Pairwise (fun a b => r a b = true) :=
      List.pairwise_mergeSort (le := r)
        (by intro a b c hab hbc; simp only [r, decide_eq_true_eq] at hab hbc ⊢; exact hbc.trans hab)
        (by
          intro a b
          simp only [r, Bool.or_eq_true, decide_eq_true_eq]
          exact le_total _ _) l₀
    rw [hsorted_def]
    exact hp'.imp fun {a b} h => by simpa only [r, decide_eq_true_eq] using h
  obtain ⟨hbnd, _, hsum_list, α, hα_nn, _, hgt, hlt, hpos⟩ :=
    M.greedyList_spec p hp i (M.sortedSegments p i) hnodup hsorted (M.budget i) (M.budget_nonneg i)
  have hsum_eq : ∀ f : M.Seg i → ℝ,
      ((M.sortedSegments p i).map f).sum = ∑ seg : M.Seg i, f seg := by
    intro f
    have htoFinset : (M.sortedSegments p i).toFinset = Finset.univ := by
      ext seg; simp [hmem seg]
    rw [← htoFinset, List.sum_toFinset _ hnodup]
  have hsum_opt : ∑ seg : M.Seg i, M.optimalSpending p i seg =
      min (M.budget i) (M.totalCapSum i) := by
    rw [optimalSpending, totalCapSum,
      ← hsum_eq (M.greedyList i (M.sortedSegments p i) (M.budget i)), ← hsum_eq (M.segCap i)]
    exact hsum_list
  have hthresh : M.IsThresholdSpending p i α (M.optimalSpending p i) :=
    ⟨⟨hbnd, hsum_opt.le.trans (min_le_left _ _)⟩, hα_nn,
      fun seg h => hgt seg (hmem seg) h,
      fun seg h => hlt seg (hmem seg) h,
      fun h => by
        rw [hsum_opt, min_eq_left]
        rw [totalCapSum, ← hsum_eq (M.segCap i)]
        exact hpos h⟩
  exact ⟨⟨α, hthresh⟩, hthresh.isOptimalSpending, hsum_opt⟩

/-- Marginal bang-per-buck threshold `α_i(p) ≥ 0` of buyer `i` at positive prices `p`, extracted
from the greedy optimal spending. -/
noncomputable def marginalBangPerBuck (p : G → ℝ) (i : I) : ℝ :=
  open scoped Classical in
  if h : ∃ α : ℝ, M.IsThresholdSpending p i α (M.optimalSpending p i) then
    Classical.choose h
  else 0

theorem isThresholdSpending_marginalBangPerBuck {p : G → ℝ} (hp : ∀ g, 0 < p g) (i : I) :
    M.IsThresholdSpending p i (M.marginalBangPerBuck p i) (M.optimalSpending p i) := by
  classical
  have hex := (M.optimalSpending_spec hp i).1
  simp only [marginalBangPerBuck, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

theorem isOptimalSpending_iff_isThresholdSpending_marginal {p : G → ℝ} (hp : ∀ g, 0 < p g)
    {i : I} {s : M.Seg i → ℝ} :
    M.IsOptimalSpending p i s ↔ M.IsThresholdSpending p i (M.marginalBangPerBuck p i) s := by
  constructor
  · intro hs_opt
    have hα_opt := M.isThresholdSpending_marginalBangPerBuck hp i
    have hopt_opt := (M.optimalSpending_spec hp i).2.1
    set α := M.marginalBangPerBuck p i
    have hutil_eq : M.spendingUtility p i (M.optimalSpending p i) = M.spendingUtility p i s :=
      le_antisymm (hs_opt.2 _ hα_opt.1) (hopt_opt.2 _ hs_opt.1)
    obtain ⟨hdiff, hterm_nn, h2_nn⟩ := spendingUtility_sub_decomp hα_opt hs_opt.1
    have hsum1_zero : ∑ seg : M.Seg i,
        (M.segBpb p i seg - α) * (M.optimalSpending p i seg - s seg) = 0 := by
      have hsum1_nn : 0 ≤ ∑ seg : M.Seg i,
          (M.segBpb p i seg - α) * (M.optimalSpending p i seg - s seg) :=
        Finset.sum_nonneg fun seg _ => hterm_nn seg
      linarith
    have h2_zero :
        α * ((∑ seg : M.Seg i, M.optimalSpending p i seg) - ∑ seg : M.Seg i, s seg) = 0 := by
      linarith
    have hterm_zero : ∀ seg : M.Seg i,
        (M.segBpb p i seg - α) * (M.optimalSpending p i seg - s seg) = 0 := fun seg =>
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hterm_nn x).1 hsum1_zero seg
        (Finset.mem_univ seg)
    refine ⟨hs_opt.1, hα_opt.2.1, fun seg hgt => ?_, fun seg hlt => ?_, fun hpos => ?_⟩
    · have h0 := hterm_zero seg
      rw [hα_opt.2.2.1 seg hgt] at h0
      have hsub := (mul_eq_zero.1 h0).resolve_left (by linarith)
      linarith
    · have h0 := hterm_zero seg
      rw [hα_opt.2.2.2.1 seg hlt] at h0
      have hsub := (mul_eq_zero.1 h0).resolve_left (by linarith)
      linarith
    · have hsub := (mul_eq_zero.1 h2_zero).resolve_left hpos.ne'
      rw [hα_opt.2.2.2.2 hpos] at hsub
      linarith
  · exact IsThresholdSpending.isOptimalSpending

/-- **Threshold characterization of optimal spending (Exercise 5.3(a))**: at positive prices `p`,
a segment spending `s` is optimal for buyer `i` if and only if it satisfies `IsThresholdSpending`
for some `α ≥ 0`. -/
theorem isOptimalSpending_iff_exists_threshold {p : G → ℝ} (hp : ∀ g, 0 < p g)
    {i : I} {s : M.Seg i → ℝ} :
    M.IsOptimalSpending p i s ↔ ∃ α : ℝ, M.IsThresholdSpending p i α s :=
  ⟨fun h => ⟨M.marginalBangPerBuck p i,
      (M.isOptimalSpending_iff_isThresholdSpending_marginal hp).1 h⟩,
   fun ⟨_, ht⟩ => ht.isOptimalSpending⟩

/-! ### Exercise 5.3(b)–(c): Max-flow equilibrium test and allocation construction -/

/-- Vertices of the spending-constraint equality network `N(p)` ([Vazirani2007],
Exercise 5.3(b)–(c), p. 133). -/
inductive SpendingFlowVertex (I G : Type*) where
  | source
  | good (g : G)
  | buyer (i : I)
  | sink
  deriving DecidableEq

private def spendingFlowVertexEquiv (I G : Type*) :
    SpendingFlowVertex I G ≃ (Unit ⊕ G) ⊕ (I ⊕ Unit) where
  toFun
    | .source => .inl (.inl ())
    | .good g => .inl (.inr g)
    | .buyer i => .inr (.inl i)
    | .sink => .inr (.inr ())
  invFun
    | .inl (.inl ()) => .source
    | .inl (.inr g) => .good g
    | .inr (.inl i) => .buyer i
    | .inr (.inr ()) => .sink
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with (⟨⟩ | g) | (i | ⟨⟩) <;> rfl

instance instFintypeSpendingFlowVertex [Fintype I] :
    Fintype (SpendingFlowVertex I G) :=
  Fintype.ofEquiv ((Unit ⊕ G) ⊕ (I ⊕ Unit))
    { toFun
        | .inl (.inl ()) => .source
        | .inl (.inr g) => .good g
        | .inr (.inl i) => .buyer i
        | .inr (.inr ()) => .sink
      invFun
        | .source => .inl (.inl ())
        | .good g => .inl (.inr g)
        | .buyer i => .inr (.inl i)
        | .sink => .inr (.inr ())
      left_inv v := by rcases v with (⟨⟩ | g) | (i | ⟨⟩) <;> rfl
      right_inv v := by cases v <;> rfl }

private theorem sum_spendingFlowVertex [Fintype I] {α : Type*} [AddCommMonoid α]
    (h : SpendingFlowVertex I G → α) :
    ∑ v : SpendingFlowVertex I G, h v =
      h .source + (∑ g : G, h (.good g)) + ((∑ i : I, h (.buyer i)) + h .sink) := by
  rw [← (spendingFlowVertexEquiv I G).symm.sum_comp]
  simp [spendingFlowVertexEquiv, Fintype.sum_sum_type]

/-- Forced spending of buyer `i` on good `g` at prices `p`: total cap of segments with bang-per-buck
strictly exceeding `marginalBangPerBuck p i`. -/
noncomputable def forcedSpend (p : G → ℝ) (i : I) (g : G) : ℝ :=
  open scoped Classical in
  ∑ k : Fin (M.segments i g).length,
    if M.marginalBangPerBuck p i < M.segBpb p i ⟨g, k⟩ then M.segCap i ⟨g, k⟩ else 0

/-- Equality-segment capacity between good `g` and buyer `i` at prices `p`: total cap of segments
with bang-per-buck equal to `marginalBangPerBuck p i`. -/
noncomputable def equalityCap (p : G → ℝ) (i : I) (g : G) : ℝ :=
  open scoped Classical in
  ∑ k : Fin (M.segments i g).length,
    if M.segBpb p i ⟨g, k⟩ = M.marginalBangPerBuck p i then M.segCap i ⟨g, k⟩ else 0

/-- Remaining flexible budget of buyer `i` after deducting forced spending. -/
noncomputable def remBudget (p : G → ℝ) (i : I) : ℝ :=
  M.budget i - ∑ g : G, M.forcedSpend p i g

/-- Remaining unsold revenue of good `g` after deducting all buyers' forced spending on `g`. -/
noncomputable def remGoodRevenue [Fintype I] (p : G → ℝ) (g : G) : ℝ :=
  p g * M.supply g - ∑ i : I, M.forcedSpend p i g

theorem forcedSpend_nonneg (p : G → ℝ) (i : I) (g : G) : 0 ≤ M.forcedSpend p i g := by
  classical
  exact Finset.sum_nonneg fun k _ => by split_ifs <;> [exact M.segCap_nonneg i _; exact le_rfl]

theorem equalityCap_nonneg (p : G → ℝ) (i : I) (g : G) : 0 ≤ M.equalityCap p i g := by
  classical
  exact Finset.sum_nonneg fun k _ => by split_ifs <;> [exact M.segCap_nonneg i _; exact le_rfl]

theorem remBudget_nonneg {p : G → ℝ} (hp : ∀ g, 0 < p g) (i : I) : 0 ≤ M.remBudget p i := by
  classical
  have ht := M.isThresholdSpending_marginalBangPerBuck hp i
  have hle : ∑ g : G, M.forcedSpend p i g ≤ ∑ seg : M.Seg i, M.optimalSpending p i seg := by
    rw [← M.sum_goodSpend_eq_sum]
    refine Finset.sum_le_sum fun g _ => ?_
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with hgt
    · rw [ht.2.2.1 ⟨g, k⟩ hgt]
    · exact (ht.1.1 ⟨g, k⟩).1
  rw [remBudget]
  linarith [ht.1.2]

/-- Bipartite flow network `N(p)` of Exercise 5.3(b)–(c) ([Vazirani2007], p. 133):
`(source, good g)` carries capacity `remGoodRevenue p g`, `(good g, buyer i)` carries capacity
`equalityCap p i g`, and `(buyer i, sink)` carries capacity `remBudget p i`. -/
noncomputable def spendingFlowNetwork [Fintype I] (p : G → ℝ) :
    SpendingFlowVertex I G → SpendingFlowVertex I G → ℝ
  | .source, .good g => M.remGoodRevenue p g
  | .good g, .buyer i => M.equalityCap p i g
  | .buyer i, .sink => M.remBudget p i
  | _, _ => 0

/-- Construct a concrete segment spending allocation from a feasible flow `f` in
`spendingFlowNetwork p` by filling forced segments completely, zeroing sub-threshold segments, and
distributing `f (.good g, .buyer i)` proportionally across equality segments of `(i, g)`. -/
noncomputable def allocationOfFlow (p : G → ℝ)
    (f : SpendingFlowVertex I G × SpendingFlowVertex I G → ℝ) (i : I) (seg : M.Seg i) : ℝ :=
  open scoped Classical in
  if M.marginalBangPerBuck p i < M.segBpb p i seg then M.segCap i seg
  else if M.segBpb p i seg = M.marginalBangPerBuck p i then
    if M.equalityCap p i seg.fst = 0 then 0
    else (f (.good seg.fst, .buyer i) / M.equalityCap p i seg.fst) * M.segCap i seg
  else 0

/-- **Exercise 5.3(c) allocation soundness** ([Vazirani2007], p. 133): if `p > 0`, forced spending
does not exceed any good's revenue, total market value equals total budget, and `f` is a feasible
flow in `spendingFlowNetwork p` of value `∑ i, remBudget p i`, then `allocationOfFlow p f` is an
exact spending-constraint market equilibrium at prices `p`. -/
theorem allocationOfFlow_isEquilibrium [Fintype I] {p : G → ℝ} (hp : ∀ g, 0 < p g)
    (hbal : ∑ g : G, p g * M.supply g = ∑ i : I, M.budget i)
    {f : SpendingFlowVertex I G × SpendingFlowVertex I G → ℝ}
    (hf : IsFeasibleRealFlow (M.spendingFlowNetwork p) .source .sink f)
    (hval : realNetOut f .source = ∑ i : I, M.remBudget p i) :
    M.IsEquilibrium (M.allocationOfFlow p f) p := by
  classical
  have hsum_rem : ∑ g : G, M.remGoodRevenue p g = ∑ i : I, M.remBudget p i := by
    simp only [remGoodRevenue, remBudget, Finset.sum_sub_distrib]
    rw [hbal, Finset.sum_comm]
  have hf_zero_in_source : ∀ u, f (u, .source) = 0 := fun u => by
    have h1 := hf.1 u .source
    have h2 := hf.2.1 u .source
    have hcap : M.spendingFlowNetwork p u .source = 0 := by cases u <;> rfl
    linarith
  have hf_zero_out_sink : ∀ v, f (.sink, v) = 0 := fun v => by
    have h1 := hf.1 .sink v
    have h2 := hf.2.1 .sink v
    have hcap : M.spendingFlowNetwork p .sink v = 0 := by cases v <;> rfl
    linarith
  have hf_src_sat : ∀ g : G, f (.source, .good g) = M.remGoodRevenue p g := by
    have hsrc : realNetOut f .source = ∑ g : G, f (.source, .good g) := by
      rw [realNetOut, sum_spendingFlowVertex, sum_spendingFlowVertex]
      have h0 : f (.source, .source) = 0 := hf_zero_in_source .source
      have h1 : ∀ i : I, f (.source, .buyer i) = 0 := fun i =>
        le_antisymm (hf.2.1 .source (.buyer i)) (hf.1 .source (.buyer i))
      have h2 : f (.source, .sink) = 0 :=
        le_antisymm (hf.2.1 .source .sink) (hf.1 .source .sink)
      simp [h0, h1, h2, hf_zero_in_source]
    have hsum_eq : ∑ g : G, f (.source, .good g) = ∑ g : G, M.remGoodRevenue p g := by
      rw [← hsrc, hval, hsum_rem]
    have hdiff0 : ∑ g : G, (M.remGoodRevenue p g - f (.source, .good g)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
    intro g
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun g' _ =>
      sub_nonneg.2 (show f (.source, .good g') ≤ M.remGoodRevenue p g' from
        hf.2.1 .source (.good g'))).1 hdiff0 g (Finset.mem_univ g)
    linarith
  have hf_good_bal : ∀ g : G, ∑ i : I, f (.good g, .buyer i) = M.remGoodRevenue p g := by
    intro g
    have hcons := hf.2.2 (.good g) (by simp) (by simp)
    rw [sum_spendingFlowVertex, sum_spendingFlowVertex] at hcons
    have hin_g : ∀ g' : G, f (.good g', .good g) = 0 := fun g' =>
      le_antisymm (hf.2.1 (.good g') (.good g)) (hf.1 (.good g') (.good g))
    have hin_b : ∀ i : I, f (.buyer i, .good g) = 0 := fun i =>
      le_antisymm (hf.2.1 (.buyer i) (.good g)) (hf.1 (.buyer i) (.good g))
    have hout_g : ∀ g' : G, f (.good g, .good g') = 0 := fun g' =>
      le_antisymm (hf.2.1 (.good g) (.good g')) (hf.1 (.good g) (.good g'))
    have hout_t : f (.good g, .sink) = 0 :=
      le_antisymm (hf.2.1 (.good g) .sink) (hf.1 (.good g) .sink)
    simp only [hin_g, hin_b, hf_zero_out_sink, hout_g, hout_t, hf_zero_in_source,
      Finset.sum_const_zero, add_zero, zero_add] at hcons
    rw [← hcons, hf_src_sat g]
  have hf_buyer_bal : ∀ i : I, ∑ g : G, f (.good g, .buyer i) = f (.buyer i, .sink) := by
    intro i
    have hcons := hf.2.2 (.buyer i) (by simp) (by simp)
    rw [sum_spendingFlowVertex, sum_spendingFlowVertex] at hcons
    have hin_s : f (.source, .buyer i) = 0 :=
      le_antisymm (hf.2.1 .source (.buyer i)) (hf.1 .source (.buyer i))
    have hin_b : ∀ i' : I, f (.buyer i', .buyer i) = 0 := fun i' =>
      le_antisymm (hf.2.1 (.buyer i') (.buyer i)) (hf.1 (.buyer i') (.buyer i))
    have hout_g : ∀ g : G, f (.buyer i, .good g) = 0 := fun g =>
      le_antisymm (hf.2.1 (.buyer i) (.good g)) (hf.1 (.buyer i) (.good g))
    have hout_b : ∀ i' : I, f (.buyer i, .buyer i') = 0 := fun i' =>
      le_antisymm (hf.2.1 (.buyer i) (.buyer i')) (hf.1 (.buyer i) (.buyer i'))
    simp only [hin_s, hin_b, hf_zero_out_sink, hout_g, hout_b, hf_zero_in_source,
      Finset.sum_const_zero, add_zero, zero_add] at hcons
    exact hcons
  have hf_sink_sat : ∀ i : I, f (.buyer i, .sink) = M.remBudget p i := by
    have hsum_eq : ∑ i : I, f (.buyer i, .sink) = ∑ i : I, M.remBudget p i := by
      calc ∑ i : I, f (.buyer i, .sink)
          = ∑ i : I, ∑ g : G, f (.good g, .buyer i) :=
              Finset.sum_congr rfl fun i _ => (hf_buyer_bal i).symm
        _ = ∑ g : G, ∑ i : I, f (.good g, .buyer i) := Finset.sum_comm
        _ = ∑ g : G, M.remGoodRevenue p g :=
              Finset.sum_congr rfl fun g _ => hf_good_bal g
        _ = ∑ i : I, M.remBudget p i := hsum_rem
    have hdiff0 : ∑ i : I, (M.remBudget p i - f (.buyer i, .sink)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
    intro i
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
      sub_nonneg.2 (show f (.buyer i', .sink) ≤ M.remBudget p i' from
        hf.2.1 (.buyer i') .sink)).1 hdiff0 i (Finset.mem_univ i)
    linarith
  have hgood_spend : ∀ i g,
      M.goodSpend i (M.allocationOfFlow p f i) g = M.forcedSpend p i g + f (.good g, .buyer i) := by
    intro i g
    rw [goodSpend, forcedSpend]
    have hsplit : ∀ k : Fin (M.segments i g).length,
        M.allocationOfFlow p f i ⟨g, k⟩ =
        (if M.marginalBangPerBuck p i < M.segBpb p i ⟨g, k⟩ then M.segCap i ⟨g, k⟩ else 0) +
        (if M.segBpb p i ⟨g, k⟩ = M.marginalBangPerBuck p i then
          if M.equalityCap p i g = 0 then 0
          else (f (.good g, .buyer i) / M.equalityCap p i g) * M.segCap i ⟨g, k⟩
        else 0) := by
      intro k
      simp only [allocationOfFlow]
      by_cases h1 : M.marginalBangPerBuck p i < M.segBpb p i ⟨g, k⟩
      · have hne : M.segBpb p i ⟨g, k⟩ ≠ M.marginalBangPerBuck p i := ne_of_gt h1
        simp [h1, hne]
      · simp [h1]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    by_cases hcap0 : M.equalityCap p i g = 0
    · have hf0 : f (.good g, .buyer i) = 0 := by
        have h1 := hf.1 (.good g) (.buyer i)
        have h2 : f (.good g, .buyer i) ≤ M.equalityCap p i g := hf.2.1 (.good g) (.buyer i)
        linarith
      simp [hcap0, hf0]
    · simp only [hcap0, ↓reduceIte]
      have hpull : ∑ k : Fin (M.segments i g).length,
          (if M.segBpb p i ⟨g, k⟩ = M.marginalBangPerBuck p i then
            (f (.good g, .buyer i) / M.equalityCap p i g) * M.segCap i ⟨g, k⟩
          else 0) =
          (f (.good g, .buyer i) / M.equalityCap p i g) * M.equalityCap p i g := by
        rw [equalityCap, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
      rw [hpull, div_mul_cancel₀ _ hcap0]
  have hbud : ∀ i, ∑ seg : M.Seg i, M.allocationOfFlow p f i seg = M.budget i := by
    intro i
    rw [← M.sum_goodSpend_eq_sum]
    simp_rw [hgood_spend i, Finset.sum_add_distrib, hf_buyer_bal i, hf_sink_sat i, remBudget]
    ring
  refine ⟨hp, fun i => ?_, hbud, fun g => ?_⟩
  · rw [M.isOptimalSpending_iff_isThresholdSpending_marginal hp]
    have hα_nn := (M.isThresholdSpending_marginalBangPerBuck hp i).2.1
    refine ⟨⟨fun seg => ?_, (hbud i).le⟩, hα_nn, fun seg hgt => ?_, fun seg hlt => ?_,
      fun _ => hbud i⟩
    · simp only [allocationOfFlow]
      split_ifs with h1 h2 h3
      · exact ⟨M.segCap_nonneg i seg, le_rfl⟩
      · exact ⟨le_rfl, M.segCap_nonneg i seg⟩
      · have hcap_pos : 0 < M.equalityCap p i seg.fst :=
          lt_of_le_of_ne (M.equalityCap_nonneg p i seg.fst) (Ne.symm h3)
        have hf_nn : 0 ≤ f (.good seg.fst, .buyer i) := hf.1 (.good seg.fst) (.buyer i)
        have hf_le : f (.good seg.fst, .buyer i) ≤ M.equalityCap p i seg.fst :=
          hf.2.1 (.good seg.fst) (.buyer i)
        have hratio_nn : 0 ≤ f (.good seg.fst, .buyer i) / M.equalityCap p i seg.fst :=
          div_nonneg hf_nn hcap_pos.le
        have hratio_le : f (.good seg.fst, .buyer i) / M.equalityCap p i seg.fst ≤ 1 :=
          (div_le_one hcap_pos).2 hf_le
        exact ⟨mul_nonneg hratio_nn (M.segCap_nonneg i seg),
          by nlinarith [M.segCap_nonneg i seg]⟩
      · exact ⟨le_rfl, M.segCap_nonneg i seg⟩
    · simp [allocationOfFlow, hgt]
    · have h1 : ¬ M.marginalBangPerBuck p i < M.segBpb p i seg := not_lt.2 hlt.le
      have h2 : M.segBpb p i seg ≠ M.marginalBangPerBuck p i := ne_of_lt hlt
      simp [allocationOfFlow, h1, h2]
  · simp_rw [hgood_spend _ g, Finset.sum_add_distrib, hf_good_bal g, remGoodRevenue]
    ring

/-- **Exercise 5.3(b)–(c) max-flow equilibrium characterization** ([Vazirani2007], p. 133):
positive prices `p` are equilibrium prices of spending-constraint market `M` if and only if
(1) forced spending does not exceed any good's revenue (`0 ≤ remGoodRevenue p g`),
(2) aggregate good revenue equals aggregate buyer budget, and
(3) the maximum `source`–`sink` flow in `spendingFlowNetwork p` equals `∑ i, remBudget p i`. -/
theorem exists_isEquilibrium_iff_isMaxRealFlow [Fintype I] {p : G → ℝ} (hp : ∀ g, 0 < p g) :
    (∃ s, M.IsEquilibrium s p) ↔
      (∀ g, 0 ≤ M.remGoodRevenue p g) ∧
      (∑ g : G, p g * M.supply g = ∑ i : I, M.budget i) ∧
      IsMaxRealFlow (M.spendingFlowNetwork p) .source .sink (∑ i : I, M.remBudget p i) := by
  classical
  constructor
  · rintro ⟨s, heq⟩
    have hthresh : ∀ i, M.IsThresholdSpending p i (M.marginalBangPerBuck p i) (s i) :=
      fun i => (M.isOptimalSpending_iff_isThresholdSpending_marginal hp).1 (heq.2.1 i)
    have hflex_split : ∀ i g,
        M.goodSpend i (s i) g = M.forcedSpend p i g +
          ∑ k : Fin (M.segments i g).length,
            if M.segBpb p i ⟨g, k⟩ = M.marginalBangPerBuck p i then s i ⟨g, k⟩ else 0 := by
      intro i g
      rw [goodSpend, forcedSpend, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases lt_trichotomy (M.segBpb p i ⟨g, k⟩) (M.marginalBangPerBuck p i) with hlt | heq' | hgt
      · have h1 : ¬ M.marginalBangPerBuck p i < M.segBpb p i ⟨g, k⟩ := not_lt.2 hlt.le
        have h2 : M.segBpb p i ⟨g, k⟩ ≠ M.marginalBangPerBuck p i := ne_of_lt hlt
        simp [h1, h2, (hthresh i).2.2.2.1 ⟨g, k⟩ hlt]
      · simp [heq']
      · have h2 : M.segBpb p i ⟨g, k⟩ ≠ M.marginalBangPerBuck p i := ne_of_gt hgt
        simp only [hgt, h2, ↓reduceIte, add_zero, (hthresh i).2.2.1 ⟨g, k⟩ hgt]
    let flex : G → I → ℝ := fun g i =>
      ∑ k : Fin (M.segments i g).length,
        if M.segBpb p i ⟨g, k⟩ = M.marginalBangPerBuck p i then s i ⟨g, k⟩ else 0
    have hflex_nn : ∀ g i, 0 ≤ flex g i := fun g i =>
      Finset.sum_nonneg fun k _ => by split_ifs <;> [exact ((hthresh i).1.1 _).1; exact le_rfl]
    have hflex_le : ∀ g i, flex g i ≤ M.equalityCap p i g := fun g i =>
      Finset.sum_le_sum fun k _ => by split_ifs <;> [exact ((hthresh i).1.1 _).2; exact le_rfl]
    have hflex_good : ∀ g, ∑ i : I, flex g i = M.remGoodRevenue p g := by
      intro g
      have hclear := heq.2.2.2 g
      simp_rw [hflex_split _ g, Finset.sum_add_distrib] at hclear
      rw [remGoodRevenue]
      linarith
    have hflex_buyer : ∀ i, ∑ g : G, flex g i = M.remBudget p i := by
      intro i
      have hbud := heq.2.2.1 i
      rw [← M.sum_goodSpend_eq_sum] at hbud
      simp_rw [hflex_split i, Finset.sum_add_distrib] at hbud
      rw [remBudget]
      linarith
    have hrem_nn : ∀ g, 0 ≤ M.remGoodRevenue p g := fun g =>
      hflex_good g ▸ Finset.sum_nonneg fun i _ => hflex_nn g i
    let f : SpendingFlowVertex I G × SpendingFlowVertex I G → ℝ := fun e =>
      match e.1, e.2 with
      | .source, .good g => M.remGoodRevenue p g
      | .good g, .buyer i => flex g i
      | .buyer i, .sink => M.remBudget p i
      | _, _ => 0
    have hf_feas : IsFeasibleRealFlow (M.spendingFlowNetwork p) .source .sink f := by
      refine ⟨?_, ?_, ?_⟩
      · rintro u v
        cases u <;> cases v <;> simp only [f, le_refl]
        · exact hrem_nn _
        · exact hflex_nn _ _
        · exact M.remBudget_nonneg hp _
      · rintro u v
        cases u <;> cases v <;> simp only [f, spendingFlowNetwork, le_refl]
        exact hflex_le _ _
      · rintro (_ | g | i | _) hs ht
        · exact absurd rfl hs
        · rw [sum_spendingFlowVertex, sum_spendingFlowVertex]
          simp [f, hflex_good g]
        · rw [sum_spendingFlowVertex, sum_spendingFlowVertex]
          simp [f, hflex_buyer i]
        · exact absurd rfl ht
    have hbal := heq.sum_price_mul_supply
    have hsum_rem : ∑ g : G, M.remGoodRevenue p g = ∑ i : I, M.remBudget p i := by
      simp only [remGoodRevenue, remBudget, Finset.sum_sub_distrib]
      rw [hbal, Finset.sum_comm]
    have hf_val : realNetOut f .source = ∑ i : I, M.remBudget p i := by
      rw [realNetOut, sum_spendingFlowVertex, sum_spendingFlowVertex]
      simp [f, hsum_rem]
    have hcut_ub : ∀ f', IsFeasibleRealFlow (M.spendingFlowNetwork p) .source .sink f' →
        realNetOut f' .source ≤ ∑ i : I, M.remBudget p i := by
      intro f' hf'
      let X : Finset (SpendingFlowVertex I G) := Finset.univ.erase .sink
      have hle := hf'.realNetOut_le_cutWeight (X := X) (by simp [X]) (by simp [X])
      have hcut : cutWeight (M.spendingFlowNetwork p) X = ∑ i : I, M.remBudget p i := by
        have hdef : cutWeight (M.spendingFlowNetwork p) X =
            ∑ u ∈ X, ∑ v ∈ Finset.univ \ X, M.spendingFlowNetwork p u v := rfl
        rw [hdef]
        have hsdiff : (Finset.univ : Finset (SpendingFlowVertex I G)) \ X = {.sink} := by
          ext v; simp [X]
        rw [hsdiff]
        simp only [Finset.sum_singleton]
        have hsum_all : ∑ u ∈ X, M.spendingFlowNetwork p u .sink =
            ∑ u : SpendingFlowVertex I G, M.spendingFlowNetwork p u .sink := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ .sink)]
          simp [X, spendingFlowNetwork]
        rw [hsum_all, sum_spendingFlowVertex]
        simp [spendingFlowNetwork]
      exact hle.trans hcut.le
    refine ⟨hrem_nn, hbal, ⟨⟨f, hf_feas, hf_val⟩, ?_⟩⟩
    rintro _ ⟨f', hf', rfl⟩
    exact hcut_ub f' hf'
  · rintro ⟨_, hbal, hmax⟩
    obtain ⟨f, hf, hval⟩ := hmax.1
    exact ⟨M.allocationOfFlow p f, M.allocationOfFlow_isEquilibrium hp hbal hf hval⟩

/-! ### Exercise 5.4: Uniqueness of equilibrium prices for spending-constraint markets -/

/-- **Exercise 5.4** ([Vazirani2007], Chapter 5, p. 133): in a spending-constraint Fisher market
where every good has positive supply (`0 < M.supply g`) and every buyer has enough positive-rate
segment capacity to exhaust her budget (`M.budget i ≤ M.posRateCapSum i`), equilibrium prices are
unique. -/
theorem price_eq_of_isEquilibrium [Fintype I] {M : SpendingConstraintMarket I G}
    (hsup : ∀ g, 0 < M.supply g) (hcap : ∀ i, M.budget i ≤ M.posRateCapSum i)
    {s₁ s₂ : ∀ i : I, M.Seg i → ℝ} {p₁ p₂ : G → ℝ}
    (heq₁ : M.IsEquilibrium s₁ p₁) (heq₂ : M.IsEquilibrium s₂ p₂) :
    p₁ = p₂ := by
  classical
  by_contra hne
  have hsum_eq : ∑ g : G, p₁ g * M.supply g = ∑ g : G, p₂ g * M.supply g := by
    rw [heq₁.sum_price_mul_supply, heq₂.sum_price_mul_supply]
  have hG_ne : (Finset.univ : Finset G).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne
    funext g
    exact absurd (Finset.mem_univ g) (hempty ▸ Finset.notMem_empty g)
  set rmax := Finset.univ.sup' hG_ne fun g => p₂ g / p₁ g
  have hrmax_gt_one : 1 < rmax := by
    by_contra hle
    push Not at hle
    have hp_le : ∀ g : G, p₂ g ≤ p₁ g := by
      intro g
      have hr : p₂ g / p₁ g ≤ rmax := Finset.le_sup' (fun g' => p₂ g' / p₁ g') (Finset.mem_univ g)
      exact (div_le_one (heq₁.1 g)).1 (hr.trans hle)
    have hdiff0 : ∑ g : G, (p₁ g - p₂ g) * M.supply g = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, hsum_eq, sub_self]
    have hterm_eq : ∀ g : G, (p₁ g - p₂ g) * M.supply g = 0 := fun g =>
      (Finset.sum_eq_zero_iff_of_nonneg fun g' _ =>
        mul_nonneg (sub_nonneg.2 (hp_le g')) (hsup g').le).1 hdiff0 g (Finset.mem_univ g)
    apply hne
    funext g
    have hsub := (mul_eq_zero.1 (hterm_eq g)).resolve_right (hsup g).ne'
    linarith
  let S : Finset G := Finset.univ.filter fun g => p₂ g / p₁ g = rmax
  have hS_ne : S.Nonempty := by
    obtain ⟨g, _, hg⟩ := Finset.exists_mem_eq_sup' hG_ne fun g => p₂ g / p₁ g
    exact ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ g, hg.symm⟩⟩
  have hp2_on_S : ∀ g ∈ S, p₂ g = rmax * p₁ g := by
    intro g hg
    have hr : p₂ g / p₁ g = rmax := (Finset.mem_filter.1 hg).2
    exact (div_eq_iff (heq₁.1 g).ne').1 hr
  have hp2_off_S : ∀ g ∉ S, p₂ g < rmax * p₁ g := by
    intro g hg
    have hle : p₂ g / p₁ g ≤ rmax := Finset.le_sup' (fun g' => p₂ g' / p₁ g') (Finset.mem_univ g)
    have hne' : p₂ g / p₁ g ≠ rmax := fun h => hg (Finset.mem_filter.2 ⟨Finset.mem_univ g, h⟩)
    exact (div_lt_iff₀ (heq₁.1 g)).1 (lt_of_le_of_ne hle hne')
  have hbuyer_le : ∀ i : I, ∑ g ∈ S, M.goodSpend i (s₂ i) g ≤ ∑ g ∈ S, M.goodSpend i (s₁ i) g := by
    intro i
    have ht₁ := (M.isOptimalSpending_iff_isThresholdSpending_marginal heq₁.1).1 (heq₁.2.1 i)
    have ht₂ := (M.isOptimalSpending_iff_isThresholdSpending_marginal heq₂.1).1 (heq₂.2.1 i)
    set α₁ := M.marginalBangPerBuck p₁ i
    set α₂ := M.marginalBangPerBuck p₂ i
    by_cases hcase : α₁ / rmax < α₂
    · refine Finset.sum_le_sum fun g hg => ?_
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hgt : α₁ < M.segBpb p₁ i ⟨g, k⟩
      · rw [ht₁.2.2.1 ⟨g, k⟩ hgt]
        exact (ht₂.1.1 ⟨g, k⟩).2
      · push Not at hgt
        have hlt₂ : M.segBpb p₂ i ⟨g, k⟩ < α₂ := by
          have heq_bpb : M.segBpb p₂ i ⟨g, k⟩ = M.segBpb p₁ i ⟨g, k⟩ / rmax := by
            simp only [segBpb, hp2_on_S g hg]
            field_simp [(heq₁.1 g).ne', (show (0 : ℝ) < rmax by linarith).ne']
          rw [heq_bpb]
          exact (div_le_div_of_nonneg_right hgt (by linarith)).trans_lt hcase
        rw [ht₂.2.2.2.1 ⟨g, k⟩ hlt₂]
        exact (ht₁.1.1 ⟨g, k⟩).1
    · push Not at hcase
      rcases ht₁.2.1.eq_or_lt with hα₁0 | hα₁_pos
      · have hpos_forced₁ : ∀ seg : M.Seg i, 0 < M.segRate i seg → s₁ i seg = M.segCap i seg := by
          intro seg hrate
          have hbpb_pos : α₁ < M.segBpb p₁ i seg := by
            rw [← hα₁0, segBpb]
            exact div_pos hrate (heq₁.1 seg.fst)
          exact ht₁.2.2.1 seg hbpb_pos
        have hcap_eq : M.posRateCapSum i = M.budget i := by
          refine le_antisymm ?_ (hcap i)
          calc M.posRateCapSum i
              = ∑ seg : M.Seg i, if 0 < M.segRate i seg then M.segCap i seg else 0 := rfl
            _ ≤ ∑ seg : M.Seg i, s₁ i seg := Finset.sum_le_sum fun seg _ => by
                  split_ifs with hrate
                  · rw [hpos_forced₁ seg hrate]
                  · exact (ht₁.1.1 seg).1
            _ = M.budget i := heq₁.2.2.1 i
        have hα₂0 : α₂ = 0 := by
          have hle0 : α₂ ≤ 0 := by
            calc α₂ ≤ α₁ / rmax := hcase
              _ = 0 := by rw [← hα₁0, zero_div]
          exact le_antisymm hle0 ht₂.2.1
        have hpos_forced₂ : ∀ seg : M.Seg i, 0 < M.segRate i seg → s₂ i seg = M.segCap i seg := by
          intro seg hrate
          have hbpb_pos : α₂ < M.segBpb p₂ i seg := by
            rw [hα₂0, segBpb]
            exact div_pos hrate (heq₂.1 seg.fst)
          exact ht₂.2.2.1 seg hbpb_pos
        have hzero_s₂ : ∀ seg : M.Seg i, ¬ 0 < M.segRate i seg → s₂ i seg = 0 := by
          have hsum_zero : ∑ seg : M.Seg i,
              (if 0 < M.segRate i seg then 0 else s₂ i seg) = 0 := by
            have hsplit : ∑ seg : M.Seg i, s₂ i seg =
                M.posRateCapSum i + ∑ seg : M.Seg i,
                  if 0 < M.segRate i seg then 0 else s₂ i seg := by
              rw [posRateCapSum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun seg _ => ?_
              split_ifs with hrate
              · rw [hpos_forced₂ seg hrate, add_zero]
              · rw [zero_add]
            linarith [heq₂.2.2.1 i]
          intro seg hnot
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => by
            split_ifs <;> [exact le_rfl; exact (ht₂.1.1 x).1]).1 hsum_zero seg (Finset.mem_univ seg)
          simpa [hnot] using h0
        refine Finset.sum_le_sum fun g _ => ?_
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases hrate : 0 < M.segRate i ⟨g, k⟩
        · rw [hpos_forced₁ ⟨g, k⟩ hrate, hpos_forced₂ ⟨g, k⟩ hrate]
        · rw [hzero_s₂ ⟨g, k⟩ hrate]
          exact (ht₁.1.1 ⟨g, k⟩).1
      · have hoff_le : ∑ g ∈ Finset.univ \ S, M.goodSpend i (s₁ i) g ≤
            ∑ g ∈ Finset.univ \ S, M.goodSpend i (s₂ i) g := by
          refine Finset.sum_le_sum fun g hg => ?_
          have hgS : g ∉ S := (Finset.mem_sdiff.1 hg).2
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hlt : M.segBpb p₁ i ⟨g, k⟩ < α₁
          · rw [ht₁.2.2.2.1 ⟨g, k⟩ hlt]
            exact (ht₂.1.1 ⟨g, k⟩).1
          · push Not at hlt
            have hrate_pos : 0 < M.segRate i ⟨g, k⟩ := by
              have hpos : 0 < M.segRate i ⟨g, k⟩ / p₁ g := hα₁_pos.trans_le hlt
              exact pos_of_mul_pos_left (by rwa [div_eq_mul_inv] at hpos)
                (inv_pos.2 (heq₁.1 g)).le
            have hgt₂ : α₂ < M.segBpb p₂ i ⟨g, k⟩ := by
              have hlt_p : p₂ g < rmax * p₁ g := hp2_off_S g hgS
              have h1 : M.segRate i ⟨g, k⟩ / (rmax * p₁ g) < M.segRate i ⟨g, k⟩ / p₂ g :=
                div_lt_div_of_pos_left hrate_pos (heq₂.1 g) hlt_p
              have h2 : M.segRate i ⟨g, k⟩ / (rmax * p₁ g) = M.segBpb p₁ i ⟨g, k⟩ / rmax := by
                simp only [segBpb]
                field_simp [(heq₁.1 g).ne', (show (0 : ℝ) < rmax by linarith).ne']
              have h3 : α₁ / rmax ≤ M.segBpb p₁ i ⟨g, k⟩ / rmax :=
                div_le_div_of_nonneg_right hlt (by linarith)
              exact hcase.trans_lt (h3.trans_lt (h2 ▸ h1))
            rw [ht₂.2.2.1 ⟨g, k⟩ hgt₂]
            exact (ht₁.1.1 ⟨g, k⟩).2
        have htot₁ : ∑ g ∈ Finset.univ \ S, M.goodSpend i (s₁ i) g +
            ∑ g ∈ S, M.goodSpend i (s₁ i) g = M.budget i := by
          rw [Finset.sum_sdiff (Finset.subset_univ S), M.sum_goodSpend_eq_sum, heq₁.2.2.1 i]
        have htot₂ : ∑ g ∈ Finset.univ \ S, M.goodSpend i (s₂ i) g +
            ∑ g ∈ S, M.goodSpend i (s₂ i) g = M.budget i := by
          rw [Finset.sum_sdiff (Finset.subset_univ S), M.sum_goodSpend_eq_sum, heq₂.2.2.1 i]
        linarith
  have hS_le : ∑ g ∈ S, p₂ g * M.supply g ≤ ∑ g ∈ S, p₁ g * M.supply g := by
    calc ∑ g ∈ S, p₂ g * M.supply g
        = ∑ g ∈ S, ∑ i : I, M.goodSpend i (s₂ i) g :=
            Finset.sum_congr rfl fun g _ => (heq₂.2.2.2 g).symm
      _ = ∑ i : I, ∑ g ∈ S, M.goodSpend i (s₂ i) g := Finset.sum_comm
      _ ≤ ∑ i : I, ∑ g ∈ S, M.goodSpend i (s₁ i) g :=
            Finset.sum_le_sum fun i _ => hbuyer_le i
      _ = ∑ g ∈ S, ∑ i : I, M.goodSpend i (s₁ i) g := Finset.sum_comm
      _ = ∑ g ∈ S, p₁ g * M.supply g :=
            Finset.sum_congr rfl fun g _ => heq₁.2.2.2 g
  have hS_pos : 0 < ∑ g ∈ S, p₁ g * M.supply g := by
    obtain ⟨g₀, hg₀⟩ := hS_ne
    exact lt_of_lt_of_le (mul_pos (heq₁.1 g₀) (hsup g₀))
      (Finset.single_le_sum (fun g _ => mul_nonneg (heq₁.1 g).le (hsup g).le) hg₀)
  have hS_eq : ∑ g ∈ S, p₂ g * M.supply g = rmax * ∑ g ∈ S, p₁ g * M.supply g := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [hp2_on_S g hg, mul_assoc]
  nlinarith

end Basic

end SpendingConstraintMarket

/-! ### Exercise 5.5: Piecewise-linear concave (PLC) Fisher markets and fixed points -/

/-- A constant-slope **quantity** segment of a separable piecewise-linear concave utility function
([Vazirani2007], Exercise 5.5, pp. 133–134): receiving up to `qtyCap` units of good `g` on this
segment yields marginal utility `rate` per unit received. -/
structure PLCSegment where
  /-- Marginal utility derived per unit of good received on this segment. -/
  rate : ℝ
  /-- Maximum quantity of good usable on this segment. -/
  qtyCap : ℝ
  /-- Marginal utility rate is nonnegative. -/
  rate_nonneg : 0 ≤ rate
  /-- Quantity capacity is nonnegative. -/
  qtyCap_nonneg : 0 ≤ qtyCap

/-- A **separable piecewise-linear concave (PLC) Fisher market** ([Vazirani2007], Exercise 5.5,
pp. 133–134): each buyer `i` has budget `budget i ≥ 0` and, for each good `g`, a finite list of
quantity-capped linear utility segments `segments i g` (the derivative steps `g_{i g}` of
`f_{i g}`). -/
structure PLCFisherMarket (I G : Type*) where
  /-- Exogenous money budget `budget i` of buyer `i`. -/
  budget : I → ℝ
  /-- Available supply `supply g` of good `g`. -/
  supply : G → ℝ
  /-- Quantity-capped utility segments of buyer `i` for good `g`. -/
  segments : I → G → List PLCSegment
  /-- Buyer budgets are nonnegative. -/
  budget_nonneg : ∀ i : I, 0 ≤ budget i
  /-- Good supplies are nonnegative. -/
  supply_nonneg : ∀ g : G, 0 ≤ supply g

namespace PLCFisherMarket

section FixedPoint

variable {I G : Type*} (M : PLCFisherMarket I G)

/-- Segment index `(g, k)` for buyer `i` in PLC Fisher market `M`. -/
abbrev Seg (i : I) := Σ g : G, Fin (M.segments i g).length

/-- Marginal utility rate of PLC segment `seg` for buyer `i`. -/
def segRate (i : I) (seg : M.Seg i) : ℝ :=
  ((M.segments i seg.fst)[seg.snd]).rate

theorem segRate_eq (i : I) (seg : M.Seg i) :
    M.segRate i seg = ((M.segments i seg.fst)[seg.snd]).rate := by rfl

/-- Quantity capacity of PLC segment `seg` for buyer `i`. -/
def segQtyCap (i : I) (seg : M.Seg i) : ℝ :=
  ((M.segments i seg.fst)[seg.snd]).qtyCap

theorem segQtyCap_eq (i : I) (seg : M.Seg i) :
    M.segQtyCap i seg = ((M.segments i seg.fst)[seg.snd]).qtyCap := by rfl

theorem segRate_nonneg (i : I) (seg : M.Seg i) : 0 ≤ M.segRate i seg :=
  ((M.segments i seg.fst)[seg.snd]).rate_nonneg

theorem segQtyCap_nonneg (i : I) (seg : M.Seg i) : 0 ≤ M.segQtyCap i seg :=
  ((M.segments i seg.fst)[seg.snd]).qtyCap_nonneg

variable [Fintype G]

/-- A segment quantity allocation `x : M.Seg i → ℝ` is budget-feasible at prices `p` if every
segment's quantity lies in `[0, segQtyCap]` and total expenditure is at most `M.budget i`. -/
@[expose] def IsFeasibleBundle (p : G → ℝ) (i : I) (x : M.Seg i → ℝ) : Prop :=
  (∀ seg, 0 ≤ x seg ∧ x seg ≤ M.segQtyCap i seg) ∧
    ∑ seg : M.Seg i, p seg.fst * x seg ≤ M.budget i

/-- Total PLC utility derived by buyer `i` from segment quantity allocation `x`. -/
def bundleUtility (i : I) (x : M.Seg i → ℝ) : ℝ :=
  ∑ seg : M.Seg i, M.segRate i seg * x seg

theorem bundleUtility_eq (i : I) (x : M.Seg i → ℝ) :
    M.bundleUtility i x = ∑ seg : M.Seg i, M.segRate i seg * x seg := by rfl

/-- Segment quantity allocation `x` is optimal for buyer `i` at prices `p`. -/
@[expose] def IsOptimalBundle (p : G → ℝ) (i : I) (x : M.Seg i → ℝ) : Prop :=
  M.IsFeasibleBundle p i x ∧
    ∀ x', M.IsFeasibleBundle p i x' → M.bundleUtility i x' ≤ M.bundleUtility i x

/-- Total quantity of good `g` allocated to buyer `i` across all segments of `(i, g)`. -/
def goodQty (i : I) (x : M.Seg i → ℝ) (g : G) : ℝ :=
  ∑ k : Fin (M.segments i g).length, x ⟨g, k⟩

omit [Fintype G] in
theorem goodQty_eq (i : I) (x : M.Seg i → ℝ) (g : G) :
    M.goodQty i x g = ∑ k : Fin (M.segments i g).length, x ⟨g, k⟩ := by rfl

/-- A **PLC Fisher market equilibrium** ([Vazirani2007], Exercise 5.5, pp. 133–134): positive
prices `p` and segment quantity allocations `x i` such that each buyer chooses an optimal bundle,
each buyer exhausts her budget, and aggregate consumption of every good equals `M.supply g`. -/
@[expose] def IsEquilibrium [Fintype I] (x : ∀ i : I, M.Seg i → ℝ) (p : G → ℝ) : Prop :=
  (∀ g, 0 < p g) ∧
    (∀ i, M.IsOptimalBundle p i (x i)) ∧
    (∀ i, ∑ seg : M.Seg i, p seg.fst * x i seg = M.budget i) ∧
    (∀ g, ∑ i : I, M.goodQty i (x i) g = M.supply g)

/-- **Induced spending-constraint market `H(p)`** ([Vazirani2007], Exercise 5.5, p. 133):
given nonnegative prices `p` (via `max 0 (p g)`), convert each quantity-capped segment
`(rate, qtyCap)` for good `g` into a spending-capped segment `(rate, max 0 (p g) * qtyCap)`,
formalizing `h_{i g}(y) = g_{i g}(y / p_g)`. -/
def toSpendingConstraint (p : G → ℝ) : SpendingConstraintMarket I G where
  budget := M.budget
  supply := M.supply
  segments i g :=
    (M.segments i g).map fun seg =>
      { rate := seg.rate
        cap := max 0 (p g) * seg.qtyCap
        rate_nonneg := seg.rate_nonneg
        cap_nonneg := mul_nonneg (le_max_left _ _) seg.qtyCap_nonneg }
  budget_nonneg := M.budget_nonneg
  supply_nonneg := M.supply_nonneg

omit [Fintype G] in
@[simp] theorem toSpendingConstraint_budget (p : G → ℝ) :
    (M.toSpendingConstraint p).budget = M.budget := by rfl

omit [Fintype G] in
@[simp] theorem toSpendingConstraint_supply (p : G → ℝ) :
    (M.toSpendingConstraint p).supply = M.supply := by rfl

/-- Canonical bijection between segment indices of `M` and `M.toSpendingConstraint p`. -/
def segEquiv (p : G → ℝ) (i : I) : M.Seg i ≃ (M.toSpendingConstraint p).Seg i where
  toFun seg := ⟨seg.fst, ⟨seg.snd.val, by simp [toSpendingConstraint, seg.snd.isLt]⟩⟩
  invFun seg := ⟨seg.fst, ⟨seg.snd.val, by simpa [toSpendingConstraint] using seg.snd.isLt⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype G] in
private theorem toSpendingConstraint_segRate (p : G → ℝ) (i : I) (seg : M.Seg i) :
    (M.toSpendingConstraint p).segRate i (M.segEquiv p i seg) = M.segRate i seg := by
  rcases seg with ⟨g, k⟩
  have h : (((M.toSpendingConstraint p).segments i g)[k.val]'(by
      simp [toSpendingConstraint, k.isLt])).rate = (M.segments i g)[k.val].rate := by
    simp [toSpendingConstraint]
  exact h

omit [Fintype G] in
private theorem toSpendingConstraint_segCap {p : G → ℝ} (hp : ∀ g, 0 ≤ p g) (i : I)
    (seg : M.Seg i) :
    (M.toSpendingConstraint p).segCap i (M.segEquiv p i seg) = p seg.fst * M.segQtyCap i seg := by
  rcases seg with ⟨g, k⟩
  have h : (((M.toSpendingConstraint p).segments i g)[k.val]'(by
      simp [toSpendingConstraint, k.isLt])).cap = p g * (M.segments i g)[k.val].qtyCap := by
    simp [toSpendingConstraint, max_eq_right (hp g)]
  exact h

/-- **Exercise 5.5 (fixed-point equivalence)** ([Vazirani2007], Chapter 5, pp. 133–134):
positive prices `p` are equilibrium prices of the piecewise-linear concave Fisher market `M` if
and only if `p` are equilibrium prices of the induced spending-constraint market
`M.toSpendingConstraint p`. -/
theorem isEquilibriumPrice_iff_spendingFixedPoint [Fintype I] {p : G → ℝ} (hp : ∀ g, 0 < p g) :
    (∃ x, M.IsEquilibrium x p) ↔ (∃ s, (M.toSpendingConstraint p).IsEquilibrium s p) := by
  have hp_nn : ∀ g, 0 ≤ p g := fun g => (hp g).le
  have hfeas_iff : ∀ (i : I) (x : M.Seg i → ℝ),
      M.IsFeasibleBundle p i x ↔
        (M.toSpendingConstraint p).IsFeasibleSpending i
          (fun seg' => p seg'.fst * x ((M.segEquiv p i).symm seg')) := by
    intro i x
    constructor
    · rintro ⟨hbnd, hsum⟩
      refine ⟨fun seg' => ?_, ?_⟩
      · set seg := (M.segEquiv p i).symm seg'
        have hcap' : (M.toSpendingConstraint p).segCap i seg' = p seg.fst * M.segQtyCap i seg := by
          have h := M.toSpendingConstraint_segCap hp_nn i seg
          simpa only [seg, Equiv.apply_symm_apply] using h
        rw [hcap']
        dsimp only
        have h1 : seg'.fst = seg.fst := rfl
        rw [h1]
        exact ⟨mul_nonneg (hp seg.fst).le (hbnd seg).1,
          mul_le_mul_of_nonneg_left (hbnd seg).2 (hp seg.fst).le⟩
      · have hsum_eq : ∑ seg' : (M.toSpendingConstraint p).Seg i,
            p seg'.fst * x ((M.segEquiv p i).symm seg') =
            ∑ seg : M.Seg i, p seg.fst * x seg :=
          Fintype.sum_equiv (M.segEquiv p i).symm _ _ fun _ => rfl
        rw [hsum_eq, toSpendingConstraint_budget]
        exact hsum
    · rintro ⟨hbnd, hsum⟩
      refine ⟨fun seg => ?_, ?_⟩
      · have h := hbnd (M.segEquiv p i seg)
        rw [M.toSpendingConstraint_segCap hp_nn i seg] at h
        have h1 : (M.segEquiv p i seg).fst = seg.fst := rfl
        have h2 : (M.segEquiv p i).symm (M.segEquiv p i seg) = seg := Equiv.symm_apply_apply _ _
        simp only [h1, h2] at h
        exact ⟨nonneg_of_mul_nonneg_right h.1 (hp seg.fst),
          le_of_mul_le_mul_left h.2 (hp seg.fst)⟩
      · have hsum_eq : ∑ seg' : (M.toSpendingConstraint p).Seg i,
            p seg'.fst * x ((M.segEquiv p i).symm seg') =
            ∑ seg : M.Seg i, p seg.fst * x seg :=
          Fintype.sum_equiv (M.segEquiv p i).symm _ _ fun _ => rfl
        rw [← hsum_eq]
        simpa only [toSpendingConstraint_budget] using hsum
  have hutil_eq : ∀ (i : I) (x : M.Seg i → ℝ),
      (M.toSpendingConstraint p).spendingUtility p i
        (fun seg' => p seg'.fst * x ((M.segEquiv p i).symm seg')) = M.bundleUtility i x := by
    intro i x
    rw [SpendingConstraintMarket.spendingUtility, bundleUtility]
    refine Fintype.sum_equiv (M.segEquiv p i).symm _ _ fun seg' => ?_
    set seg := (M.segEquiv p i).symm seg'
    have hr : (M.toSpendingConstraint p).segRate i seg' = M.segRate i seg := by
      have h := M.toSpendingConstraint_segRate p i seg
      simpa only [seg, Equiv.apply_symm_apply] using h
    have h1 : seg'.fst = seg.fst := rfl
    simp only [SpendingConstraintMarket.segBpb, hr, h1]
    field_simp [(hp seg.fst).ne']
  constructor
  · rintro ⟨x, -, hopt, hbud, hclear⟩
    refine ⟨fun i seg' => p seg'.fst * x i ((M.segEquiv p i).symm seg'), hp, fun i => ?_,
      fun i => ?_, fun g => ?_⟩
    · refine ⟨(hfeas_iff i (x i)).1 (hopt i).1, fun s' hs' => ?_⟩
      let x' : M.Seg i → ℝ := fun seg => s' (M.segEquiv p i seg) / p seg.fst
      have hs'_eq : (fun seg' => p seg'.fst * x' ((M.segEquiv p i).symm seg')) = s' := by
        funext seg'
        have h1 : ((M.segEquiv p i).symm seg').fst = seg'.fst := rfl
        simp [x', h1, mul_div_cancel₀ _ (hp seg'.fst).ne']
      have hx'_feas : M.IsFeasibleBundle p i x' := (hfeas_iff i x').2 (hs'_eq.symm ▸ hs')
      have hle := (hopt i).2 x' hx'_feas
      rw [← hutil_eq i (x i), ← hutil_eq i x', hs'_eq] at hle
      exact hle
    · have hsum_eq : ∑ seg' : (M.toSpendingConstraint p).Seg i,
          p seg'.fst * x i ((M.segEquiv p i).symm seg') =
          ∑ seg : M.Seg i, p seg.fst * x i seg :=
        Fintype.sum_equiv (M.segEquiv p i).symm _ _ fun _ => rfl
      rw [hsum_eq, toSpendingConstraint_budget]
      exact hbud i
    · have hgs : ∀ i : I,
          (M.toSpendingConstraint p).goodSpend i
            (fun seg' => p seg'.fst * x i ((M.segEquiv p i).symm seg')) g =
          p g * M.goodQty i (x i) g := by
        intro i
        rw [SpendingConstraintMarket.goodSpend, goodQty, Finset.mul_sum]
        refine Fintype.sum_equiv (finCongr (by simp [toSpendingConstraint])) _ _ fun k => ?_
        rfl
      simp_rw [hgs, ← Finset.mul_sum, hclear g, toSpendingConstraint_supply]
  · rintro ⟨s, -, hopt, hbud, hclear⟩
    let x : ∀ i : I, M.Seg i → ℝ := fun i seg => s i (M.segEquiv p i seg) / p seg.fst
    have hs_eq : ∀ i, (fun seg' => p seg'.fst * x i ((M.segEquiv p i).symm seg')) = s i := by
      intro i; funext seg'
      have h1 : ((M.segEquiv p i).symm seg').fst = seg'.fst := rfl
      simp [x, h1, mul_div_cancel₀ _ (hp seg'.fst).ne']
    refine ⟨x, hp, fun i => ?_, fun i => ?_, fun g => ?_⟩
    · refine ⟨(hfeas_iff i (x i)).2 (by rw [hs_eq i]; exact (hopt i).1), fun x' hx' => ?_⟩
      have hs'_feas := (hfeas_iff i x').1 hx'
      have hle := (hopt i).2 _ hs'_feas
      have hu1 := hutil_eq i x'
      have hu2 := hutil_eq i (x i)
      rw [hs_eq i] at hu2
      rw [← hu1, ← hu2]
      exact hle
    · have hsum_eq : ∑ seg : M.Seg i, p seg.fst * x i seg =
          ∑ seg' : (M.toSpendingConstraint p).Seg i, s i seg' := by
        rw [← hs_eq i]
        exact (Fintype.sum_equiv (M.segEquiv p i).symm _ _ fun _ => rfl).symm
      rw [hsum_eq]
      simpa only [toSpendingConstraint_budget] using hbud i
    · have hgs : ∀ i : I,
          p g * M.goodQty i (x i) g = (M.toSpendingConstraint p).goodSpend i (s i) g := by
        intro i
        rw [SpendingConstraintMarket.goodSpend, goodQty, Finset.mul_sum]
        refine Fintype.sum_equiv (finCongr (by simp [toSpendingConstraint])) _ _ fun k => ?_
        have hcast : M.segEquiv p i ⟨g, k⟩ = ⟨g, finCongr (by simp [toSpendingConstraint]) k⟩ := rfl
        simp only [x, hcast, mul_div_cancel₀ _ (hp g).ne']
      have hmul : p g * ∑ i : I, M.goodQty i (x i) g = p g * M.supply g := by
        rw [Finset.mul_sum]
        simp_rw [hgs]
        simpa only [toSpendingConstraint_supply] using hclear g
      exact mul_left_cancel₀ (hp g).ne' hmul

/-- **Exercise 5.5 combined with Exercise 5.4** ([Vazirani2007], Chapter 5, pp. 133–134):
if `p'` is an equilibrium price vector of the spending-constraint market
`M.toSpendingConstraint p` (whose equilibrium prices are unique under positive supply and
sufficient positive-rate capacity), then `p = p'` if and only if `p` is an equilibrium price
vector of the PLC Fisher market `M`. -/
theorem isEquilibriumPrice_iff_eq_spendingEquilibrium [Fintype I] {p p' : G → ℝ}
    (hp : ∀ g, 0 < p g)
    (hsup : ∀ g, 0 < M.supply g)
    (hcap : ∀ i, M.budget i ≤ (M.toSpendingConstraint p).posRateCapSum i)
    {s' : ∀ i : I, (M.toSpendingConstraint p).Seg i → ℝ}
    (heq' : (M.toSpendingConstraint p).IsEquilibrium s' p') :
    p = p' ↔ ∃ x, M.IsEquilibrium x p := by
  rw [M.isEquilibriumPrice_iff_spendingFixedPoint hp]
  constructor
  · rintro rfl
    exact ⟨s', heq'⟩
  · rintro ⟨s, hs⟩
    exact SpendingConstraintMarket.price_eq_of_isEquilibrium hsup hcap hs heq'

end FixedPoint

end PLCFisherMarket

end Cslib.GameTheory.Market
